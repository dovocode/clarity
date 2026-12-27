//! Local simplification, proof-guided CFG optimization and translation validation.
use super::{
    BlockId, CoupledModLane, FuncId, IrBinOp, IrBlock, IrFunction, IrInst, IrProgram, IrTerminator,
    IrType, IrUnaryOp, SimdFloatOp, SlotId, VReg,
};
use crate::formal::smt::{Formula, ProofResult, SolverMode, Term, VarSort, prove_valid};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct EliminatedCheck {
    pub function: String,
    pub block: BlockId,
    pub kind: String,
    pub reason: String,
}

#[derive(Debug, Clone, Default)]
pub struct OptimizationReport {
    pub constants_folded: usize,
    pub copies_propagated: usize,
    pub eliminated_checks: Vec<EliminatedCheck>,
    pub branches_pruned: usize,
    pub dead_insts_removed: usize,
    pub unreachable_blocks_removed: usize,
    pub functions_inlined: usize,
    pub hoisted_insts: usize,
    pub gvn_eliminated: usize,
    pub dead_stores_eliminated: usize,
    pub loops_unrolled: usize,
    pub loops_rotated: usize,
    pub affine_loops_accelerated: usize,
    pub tail_calls_looped: usize,
    pub lists_scalar_replaced: usize,
    pub diamonds_if_converted: usize,
    pub qr_sums_reduced: usize,
    pub list_sums_vectorized: usize,
    pub summary_lists_deforested: usize,
    pub modular_recurrences_accelerated: usize,
    pub cyclic_loops_accelerated: usize,
    pub float_cyclic_loops_accelerated: usize,
    pub capabilities_specialized: usize,
    pub string_compares_fused: usize,
    pub bounds_checks_elided: usize,
    pub soa_lists_split: usize,
    pub vector_kernels_recognized: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TranslationValidationVerdict {
    ProvedEquivalent,
    Skipped(String),
    Mismatch(String),
}

#[derive(Debug, Clone)]
pub struct TranslationValidationOutcome {
    pub function: String,
    pub verdict: TranslationValidationVerdict,
}

/// Optimize in place assuming callers satisfy the input contracts. Surviving
/// blocks retain their IDs so eliminated checks refer to the original CFG.
pub fn optimize_program(program: &mut IrProgram, solver: SolverMode) -> OptimizationReport {
    let mut report = OptimizationReport::default();
    let mut pruned_by_precondition = HashSet::new();

    // Phase 1: self-tail-call-to-loop conversion, slot promotion, local simplification,
    // record/list SROA, proof-guided check/branch elimination, and dead code removal.
    for func in &mut program.functions {
        if tail_calls_to_loops(func, &mut report) {
            eliminate_dead_stores(func, &mut report);
            merge_linear_blocks(func);
        }
        promote_single_write_slots(func);
        for block in &mut func.blocks {
            simplify(&func.name, &func.vreg_types, block, &mut report);
        }
        remove_dead_code(func, &mut report);
        let mut sroa_changed = false;
        if scalar_replace_records(func) {
            sroa_changed = true;
        }
        if scalar_replace_lists(func, &mut report) {
            sroa_changed = true;
        }
        if sroa_changed {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }
        let checks_before = report.eliminated_checks.len();
        let branches_before = report.branches_pruned;
        prove_checks(func, solver, &mut report);
        if report.branches_pruned != branches_before && !func.hints.preconditions.is_empty() {
            pruned_by_precondition.insert(func.id);
        }
        remove_dead_code(func, &mut report);
        if report.eliminated_checks.len() != checks_before
            || report.branches_pruned != branches_before
        {
            promote_single_write_slots(func);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
            let mut sroa2 = false;
            if scalar_replace_records(func) {
                sroa2 = true;
            }
            if scalar_replace_lists(func, &mut report) {
                sroa2 = true;
            }
            if sroa2 {
                for block in &mut func.blocks {
                    simplify(&func.name, &func.vreg_types, block, &mut report);
                }
                remove_dead_code(func, &mut report);
            }
        }
    }

    // Phase 1.5: compile-time `provide` capability monomorphization / devirtualization.
    // Rewrites known `CallCap`s into direct `Call`s to handler thunks and specializes
    // callees receiving `AllocCap` arguments so Phase 2 inlining eliminates indirect calls.
    for _ in 0..3 {
        let before = report.capabilities_specialized;
        specialize_capabilities(program, &mut report);
        if report.capabilities_specialized == before {
            break;
        }
        for func in &mut program.functions {
            promote_single_write_slots(func);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }
    }

    // Phase 2: inline small non-recursive functions and simplify exposed code.
    for _ in 0..3 {
        let modified = inline_functions(program, &pruned_by_precondition, &mut report);
        if modified.is_empty() {
            break;
        }
        for func in &mut program.functions {
            if modified.contains(&func.id) {
                promote_single_write_slots(func);
                for block in &mut func.blocks {
                    simplify(&func.name, &func.vreg_types, block, &mut report);
                }
                remove_dead_code(func, &mut report);
                let mut sroa_changed = false;
                if scalar_replace_records(func) {
                    sroa_changed = true;
                }
                if scalar_replace_lists(func, &mut report) {
                    sroa_changed = true;
                }
                if sroa_changed {
                    for block in &mut func.blocks {
                        simplify(&func.name, &func.vreg_types, block, &mut report);
                    }
                    remove_dead_code(func, &mut report);
                }
                let branches_before = report.branches_pruned;
                prove_checks(func, solver, &mut report);
                if report.branches_pruned != branches_before
                    && !func.hints.preconditions.is_empty()
                {
                    pruned_by_precondition.insert(func.id);
                }
                remove_dead_code(func, &mut report);
            }
        }
    }

    // Phase 2.5: algebraic string-compare fusion (`StrConcat`/`IntToStr`/`BoolToStr`
    // compared with `ConstStr` or each other -> zero-alloc scalar comparisons).
    fuse_string_compares(program, &mut report);

    // Phase 3: linear block merging, dominator-tree GVN/CSE, dead store elimination,
    // diamond/triangle if-conversion, LICM, SIMD list-sum recognition, O(1) quotient-remainder
    // sum reduction, O(log N) affine recurrence acceleration, and 4x counted loop unrolling.
    for func in &mut program.functions {
        if merge_linear_blocks(func) {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let gvn_before = report.gvn_eliminated;
        let dse_before = report.dead_stores_eliminated;
        gvn_cse(func, &mut report);
        eliminate_dead_stores(func, &mut report);
        if report.gvn_eliminated != gvn_before || report.dead_stores_eliminated != dse_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let ifc_before = report.diamonds_if_converted;
        if_convert_diamonds(func, &mut report);
        if report.diamonds_if_converted != ifc_before {
            remove_dead_code(func, &mut report);
            merge_linear_blocks(func);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            gvn_cse(func, &mut report);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let hoisted_before = report.hoisted_insts;
        licm(func, &mut report);
        if report.hoisted_insts != hoisted_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let bounds_before = report.bounds_checks_elided;
        eliminate_list_bounds_checks(func, &mut report);
        if report.bounds_checks_elided != bounds_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let soa_before = report.soa_lists_split;
        scalarize_record_lists_soa(func, &mut report);
        if report.soa_lists_split != soa_before {
            promote_single_write_slots(func);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            remove_dead_code(func, &mut report);
            licm(func, &mut report);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let list_sum_before = report.list_sums_vectorized;
        recognize_list_sum_simd(func, &mut report);
        if report.list_sums_vectorized != list_sum_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let deforested_before = report.summary_lists_deforested;
        deforest_summary_lists(func, &mut report);
        if report.summary_lists_deforested != deforested_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            gvn_cse(func, &mut report);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let vec_before = report.vector_kernels_recognized;
        recognize_vector_kernels(func, &mut report);
        if report.vector_kernels_recognized != vec_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            remove_dead_code(func, &mut report);
        }

        let qr_before = report.qr_sums_reduced;
        reduce_quotient_remainder_sums(func, &mut report);
        if report.qr_sums_reduced != qr_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
            if merge_linear_blocks_with_entry(func, true) {
                for block in &mut func.blocks {
                    simplify(&func.name, &func.vreg_types, block, &mut report);
                }
                eliminate_dead_stores(func, &mut report);
                for block in &mut func.blocks {
                    simplify(&func.name, &func.vreg_types, block, &mut report);
                }
                remove_dead_code(func, &mut report);
            }
        }

        let accel_before = report.affine_loops_accelerated;
        accelerate_affine_recurrences(func, &mut report);
        if report.affine_loops_accelerated != accel_before {
            remove_dead_code(func, &mut report);
            merge_linear_blocks_with_entry(func, true);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let mod_lin_before = report.modular_recurrences_accelerated;
        accelerate_modular_linear_recurrence(func, &mut report);
        if report.modular_recurrences_accelerated != mod_lin_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            remove_dead_code(func, &mut report);
            if merge_linear_blocks_with_entry(func, true) {
                for block in &mut func.blocks {
                    simplify(&func.name, &func.vreg_types, block, &mut report);
                }
                eliminate_dead_stores(func, &mut report);
                remove_dead_code(func, &mut report);
            }
            if reduce_mod_linear_periods(func, &mut report) {
                for block in &mut func.blocks {
                    simplify(&func.name, &func.vreg_types, block, &mut report);
                }
                eliminate_dead_stores(func, &mut report);
                remove_dead_code(func, &mut report);
                if merge_linear_blocks_with_entry(func, true) {
                    for block in &mut func.blocks {
                        simplify(&func.name, &func.vreg_types, block, &mut report);
                    }
                    eliminate_dead_stores(func, &mut report);
                    remove_dead_code(func, &mut report);
                }
            }
        }

        let cyc_before = report.cyclic_loops_accelerated;
        accelerate_autonomous_cycles(func, &mut report);
        if report.cyclic_loops_accelerated != cyc_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            remove_dead_code(func, &mut report);
        }

        let flt_cyc_before = report.float_cyclic_loops_accelerated;
        accelerate_cyclic_float_accumulators(func, &mut report);
        if report.float_cyclic_loops_accelerated != flt_cyc_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            remove_dead_code(func, &mut report);
        }

        if eval_pure_constant_prefix(func, &mut report) {
            promote_single_write_slots(func);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            remove_dead_code(func, &mut report);
        }

        let unrolled_before = report.loops_unrolled;
        unroll_counted_loops(func, &mut report);
        if report.loops_unrolled != unrolled_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            reassociate_const_adds(func);
            eliminate_dead_stores(func, &mut report);
            gvn_cse(func, &mut report);
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            remove_dead_code(func, &mut report);
        }

        let rotated_before = report.loops_rotated;
        rotate_counted_loops(func, &mut report);
        if report.loops_rotated != rotated_before {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, &mut report);
            }
            eliminate_dead_stores(func, &mut report);
            remove_dead_code(func, &mut report);
        }
    }

    fold_const_return_calls(program, &mut report);
    fuse_string_compares(program, &mut report);
    fold_const_str_ops(program, &mut report);

    report
}

impl OptimizationReport {
    fn eliminate(&mut self, function: &str, block: BlockId, inst: &mut IrInst) {
        let (kind, reason) = match inst {
            IrInst::AssertNonZero { reason, .. } => ("AssertNonZero", reason),
            IrInst::AssertInBounds { reason, .. } => ("AssertInBounds", reason),
            _ => unreachable!(),
        };
        self.eliminated_checks.push(EliminatedCheck {
            function: function.into(),
            block,
            kind: kind.into(),
            reason: std::mem::take(reason),
        });
        *inst = IrInst::Nop;
    }
}

// One exhaustive operand walk for copy propagation and liveness, including captures.
fn operands(inst: &mut IrInst, mut visit: impl FnMut(&mut VReg)) {
    use IrInst::*;
    match inst {
        ConstInt { .. }
        | ConstFloat { .. }
        | ConstBool { .. }
        | ConstStr { .. }
        | LoadSlot { .. }
        | Nop => {}
        Copy { src, .. }
        | BitcastFloatToInt { src, .. }
        | BitcastIntToFloat { src, .. }
        | UnaryOp { src, .. } => visit(src),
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
        | FileRead { path: val, .. }
        | CMemRead { ptr: val, .. }
        | CReadCStr { ptr: val, .. } => visit(val),
        ClockMs { .. } | CCallbackPtr { .. } => {}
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
        | CMemWrite {
            ptr: lhs,
            val: rhs,
            ..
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
            inputs.iter_mut().for_each(visit);
        }
        CoupledModSum { steps, lanes, .. } => {
            visit(steps);
            for lane in lanes {
                visit(&mut lane.init);
            }
        }
        AllocRecord { fields: args, .. }
        | ListNew { elems: args, .. }
        | Call { args, .. }
        | CCall { args, .. }
        | HostStdCall { args, .. } => args.iter_mut().for_each(visit),
        CallCap { cap, args, .. } => {
            visit(cap);
            args.iter_mut().for_each(visit);
        }
        AllocCap { methods, .. } => {
            for (_, captures) in methods {
                captures.iter_mut().for_each(&mut visit);
            }
        }
    }
}

fn term_operand(term: &mut IrTerminator) -> Option<&mut VReg> {
    match term {
        IrTerminator::Branch { cond, .. } | IrTerminator::Return(Some(cond)) => Some(cond),
        _ => None,
    }
}

fn is_float_vreg(vreg_types: &[IrType], reg: VReg) -> bool {
    vreg_types.get(reg.0 as usize) == Some(&IrType::Float)
}

fn is_float_inst(vreg_types: &[IrType], inst: &IrInst) -> bool {
    if let Some(dst) = inst.dst()
        && is_float_vreg(vreg_types, dst)
    {
        return true;
    }
    match *inst {
        IrInst::BinOp { lhs, rhs, .. } => {
            is_float_vreg(vreg_types, lhs) || is_float_vreg(vreg_types, rhs)
        }
        IrInst::UnaryOp { src, .. } => is_float_vreg(vreg_types, src),
        _ => false,
    }
}

#[derive(Clone, Copy)]
enum Constant {
    Int(i64),
    Bool(bool),
}

fn fold(inst: &IrInst, known: &HashMap<VReg, Constant>, vreg_types: &[IrType]) -> Option<Constant> {
    if is_float_inst(vreg_types, inst) {
        return None;
    }
    use Constant::*;
    use IrBinOp::*;
    let int = |reg: VReg| match known.get(&reg) {
        Some(Int(n)) => Some(*n),
        _ => None,
    };
    Some(match *inst {
        IrInst::BinOp { op, lhs, rhs, .. } => match (*known.get(&lhs)?, *known.get(&rhs)?) {
            (Int(a), Int(b)) => match op {
                Add => Int(a.wrapping_add(b)),
                Sub => Int(a.wrapping_sub(b)),
                Mul => Int(a.wrapping_mul(b)),
                Div => Int(a.checked_div(b)?),
                Mod if b != 0 => Int(a.wrapping_rem(b)),
                Eq => Bool(a == b),
                Neq => Bool(a != b),
                Lt => Bool(a < b),
                Lte => Bool(a <= b),
                Gt => Bool(a > b),
                Gte => Bool(a >= b),
                _ => return None,
            },
            (Bool(a), Bool(b)) => Bool(match op {
                And => a && b,
                Or => a || b,
                Eq => a == b,
                Neq => a != b,
                _ => return None,
            }),
            _ => return None,
        },
        IrInst::UnaryOp { op, src, .. } => match (op, *known.get(&src)?) {
            (IrUnaryOp::Not, Bool(b)) => Bool(!b),
            (IrUnaryOp::Neg, Int(n)) => Int(n.wrapping_neg()),
            _ => return None,
        },
        IrInst::Clamp { val, low, high, .. } => Int(int(val)?.max(int(low)?).min(int(high)?)),
        IrInst::PercentRound {
            val,
            rate,
            subtract,
            ..
        } => {
            let rate = i128::from(int(rate)?);
            let factor = if subtract { 100 - rate } else { 100 + rate };
            Int((i128::from(int(val)?) * factor + 50).div_euclid(100) as i64)
        }
        IrInst::ModLinearSum {
            init,
            mul,
            add,
            modulus,
            steps,
            ..
        } => {
            let s0 = int(init)?;
            let n = int(steps)?;
            if modulus < 2 || !(0..modulus).contains(&s0) || !(0..=64).contains(&n) {
                return None;
            }
            Int(eval_mod_linear_sum_small(s0, mul, add, modulus, n))
        }
        _ => return None,
    })
}

fn algebraic_simplify(
    inst: &IrInst,
    known: &HashMap<VReg, Constant>,
    unary_defs: &HashMap<VReg, (IrUnaryOp, VReg)>,
    vreg_types: &[IrType],
) -> Option<IrInst> {
    use Constant::*;
    use IrBinOp::*;
    if let IrInst::Select {
        dst,
        cond,
        then_val,
        else_val,
    } = *inst
    {
        if then_val == else_val {
            return Some(IrInst::Copy { dst, src: then_val });
        }
        return match known.get(&cond).copied() {
            Some(Bool(true)) => Some(IrInst::Copy { dst, src: then_val }),
            Some(Bool(false)) => Some(IrInst::Copy { dst, src: else_val }),
            _ => None,
        };
    }
    if is_float_inst(vreg_types, inst) {
        return None;
    }
    match *inst {
        IrInst::BinOp { dst, op, lhs, rhs } => {
            if lhs == rhs {
                return Some(match op {
                    Sub => IrInst::ConstInt { dst, value: 0 },
                    Eq | Lte | Gte => IrInst::ConstBool { dst, value: true },
                    Neq | Lt | Gt => IrInst::ConstBool { dst, value: false },
                    _ => return None,
                });
            }
            let l = known.get(&lhs).copied();
            let r = known.get(&rhs).copied();
            match op {
                Add => match (l, r) {
                    (_, Some(Int(0))) => Some(IrInst::Copy { dst, src: lhs }),
                    (Some(Int(0)), _) => Some(IrInst::Copy { dst, src: rhs }),
                    _ => None,
                },
                Sub => match r {
                    Some(Int(0)) => Some(IrInst::Copy { dst, src: lhs }),
                    _ => None,
                },
                Mul => match (l, r) {
                    (_, Some(Int(1))) => Some(IrInst::Copy { dst, src: lhs }),
                    (Some(Int(1)), _) => Some(IrInst::Copy { dst, src: rhs }),
                    (_, Some(Int(0))) | (Some(Int(0)), _) => Some(IrInst::ConstInt { dst, value: 0 }),
                    _ => None,
                },
                Div => match r {
                    Some(Int(1)) => Some(IrInst::Copy { dst, src: lhs }),
                    _ => None,
                },
                Mod => match r {
                    Some(Int(1)) => Some(IrInst::ConstInt { dst, value: 0 }),
                    _ => None,
                },
                And => match (l, r) {
                    (Some(Bool(true)), _) => Some(IrInst::Copy { dst, src: rhs }),
                    (_, Some(Bool(true))) => Some(IrInst::Copy { dst, src: lhs }),
                    (Some(Bool(false)), _) | (_, Some(Bool(false))) => {
                        Some(IrInst::ConstBool { dst, value: false })
                    }
                    _ => None,
                },
                Or => match (l, r) {
                    (Some(Bool(false)), _) => Some(IrInst::Copy { dst, src: rhs }),
                    (_, Some(Bool(false))) => Some(IrInst::Copy { dst, src: lhs }),
                    (Some(Bool(true)), _) | (_, Some(Bool(true))) => {
                        Some(IrInst::ConstBool { dst, value: true })
                    }
                    _ => None,
                },
                _ => None,
            }
        }
        IrInst::UnaryOp { dst, op, src } => match unary_defs.get(&src) {
            Some(&(prev_op, inner)) if prev_op == op => Some(IrInst::Copy { dst, src: inner }),
            _ => None,
        },
        _ => None,
    }
}

fn simplify(
    name: &str,
    vreg_types: &[IrType],
    block: &mut IrBlock,
    report: &mut OptimizationReport,
) {
    let mut known = HashMap::new();
    let mut aliases = HashMap::new();
    let mut unary_defs = HashMap::new();
    let mut slot_values: HashMap<SlotId, VReg> = HashMap::new();
    let mut copies = 0;
    let mut propagate = |reg: &mut VReg, aliases: &HashMap<VReg, VReg>| {
        if let Some(&src) = aliases.get(reg) {
            *reg = src;
            copies += 1;
        }
    };
    for inst in &mut block.insts {
        operands(inst, |r| propagate(r, &aliases));
        if let IrInst::LoadSlot { dst, slot } = *inst
            && let Some(&val) = slot_values.get(&slot)
        {
            *inst = IrInst::Copy { dst, src: val };
        }
        if let Some(value) = fold(inst, &known, vreg_types) {
            let dst = inst.dst().unwrap();
            *inst = match value {
                Constant::Int(value) => IrInst::ConstInt { dst, value },
                Constant::Bool(value) => IrInst::ConstBool { dst, value },
            };
            report.constants_folded += 1;
        } else if let Some(simplified) = algebraic_simplify(inst, &known, &unary_defs, vreg_types) {
            if matches!(
                simplified,
                IrInst::ConstInt { .. } | IrInst::ConstBool { .. }
            ) {
                report.constants_folded += 1;
            }
            *inst = simplified;
        }
        match *inst {
            IrInst::ConstInt { dst, value } => {
                known.insert(dst, Constant::Int(value));
            }
            IrInst::ConstBool { dst, value } => {
                known.insert(dst, Constant::Bool(value));
            }
            IrInst::Copy { dst, src } => {
                aliases.insert(dst, src);
            }
            IrInst::LoadSlot { dst, slot } => {
                slot_values.insert(slot, dst);
            }
            IrInst::StoreSlot { slot, val } => {
                slot_values.insert(slot, val);
            }
            IrInst::UnaryOp { dst, op, src }
                if !is_float_vreg(vreg_types, dst) && !is_float_vreg(vreg_types, src) =>
            {
                unary_defs.insert(dst, (op, src));
            }
            IrInst::AssertNonZero { val, .. } if matches!(known.get(&val), Some(Constant::Int(n)) if *n != 0) =>
            {
                report.eliminate(name, block.id, inst);
            }
            _ => {}
        }
    }
    if let Some(reg) = term_operand(&mut block.term) {
        propagate(reg, &aliases);
    }
    report.copies_propagated += copies;
    if let IrTerminator::Branch {
        cond,
        then_bb,
        else_bb,
    } = block.term
        && let Some(Constant::Bool(b)) = known.get(&cond)
    {
        block.term = IrTerminator::Jump(if *b { then_bb } else { else_bb });
        report.branches_pruned += 1;
    }
}

/// Merge linear non-entry jump chains `A -> Jump(B)` where `B` has `A` as its
/// sole predecessor (`A != BlockId(0)`, `B != BlockId(0)`, `A != B`).
fn merge_linear_blocks(func: &mut IrFunction) -> bool {
    merge_linear_blocks_with_entry(func, false)
}

/// Merge linear jump chains `A -> Jump(B)` where `B` has `A` as its sole
/// predecessor (`B != BlockId(0)`, `A != B`). When `allow_entry` is true,
/// `BlockId(0)` may absorb its sole linear successor while retaining `BlockId(0)`.
fn merge_linear_blocks_with_entry(func: &mut IrFunction, allow_entry: bool) -> bool {
    let mut changed = false;
    loop {
        let indices = block_indices(func);
        let mut preds: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
        for block in &func.blocks {
            for succ in successors(&block.term) {
                preds.entry(succ).or_default().push(block.id);
            }
        }
        let mut merge_pair: Option<(usize, usize)> = None;
        for (a_idx, block) in func.blocks.iter().enumerate() {
            if !allow_entry && block.id == BlockId(0) {
                continue;
            }
            if let IrTerminator::Jump(b_id) = block.term
                && b_id != BlockId(0)
                && b_id != block.id
                && preds
                    .get(&b_id)
                    .is_some_and(|ps| ps.len() == 1 && ps[0] == block.id)
                && let Some(&b_idx) = indices.get(&b_id)
            {
                merge_pair = Some((a_idx, b_idx));
                break;
            }
        }
        let Some((a_idx, b_idx)) = merge_pair else {
            break;
        };
        let b_block = func.blocks.remove(b_idx);
        let adj_a = if b_idx < a_idx { a_idx - 1 } else { a_idx };
        func.blocks[adj_a].insts.extend(b_block.insts);
        func.blocks[adj_a].term = b_block.term;
        changed = true;
    }
    changed
}

/// Convert self-tail calls into an explicit SSA loop over parameter slots.
/// Runs in Phase 1 before `promote_single_write_slots` and inlining so every
/// self-tail-recursive function gets O(1) stack space on all targets and
/// becomes eligible for loop optimizations such as O(log N) affine acceleration.
fn tail_calls_to_loops(func: &mut IrFunction, report: &mut OptimizationReport) -> bool {
    if func.is_handler_thunk || func.params.len() != func.param_vregs.len() {
        return false;
    }
    let Some(entry_idx) = func.blocks.iter().position(|b| b.id == BlockId(0)) else {
        return false;
    };

    let mut tail_sites: Vec<(usize, usize)> = Vec::new();
    for (b_idx, block) in func.blocks.iter().enumerate() {
        let ret_target = match block.term {
            IrTerminator::Return(r) => r,
            _ => continue,
        };
        for (i_idx, inst) in block.insts.iter().enumerate() {
            let IrInst::Call {
                dst,
                func: callee,
                args,
            } = inst
            else {
                continue;
            };
            if *callee != func.id || args.len() != func.param_vregs.len() {
                continue;
            }
            let mut tracked = *dst;
            let mut ok = true;
            for tail_inst in &block.insts[i_idx + 1..] {
                match *tail_inst {
                    IrInst::Nop => {}
                    IrInst::Copy { dst: cd, src: cs } if tracked == Some(cs) => {
                        tracked = Some(cd);
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                continue;
            }
            let ret_matches = match (ret_target, tracked) {
                (Some(rv), Some(tv)) => rv == tv,
                (None, None) => true,
                (None, Some(_)) if func.return_type == IrType::Void => true,
                _ => false,
            };
            if ret_matches {
                tail_sites.push((b_idx, i_idx));
                break;
            }
        }
    }
    if tail_sites.is_empty() {
        return false;
    }

    let n_params = func.param_vregs.len();
    let param_set: HashSet<VReg> = func.param_vregs.iter().copied().collect();
    let mut existing_param_slots: Option<Vec<SlotId>> = None;
    if func.blocks[entry_idx].insts.len() >= n_params {
        let mut slots = Vec::with_capacity(n_params);
        let mut seen_slots = HashSet::new();
        let mut prefix_ok = true;
        for (i, &pv) in func.param_vregs.iter().enumerate() {
            if let IrInst::StoreSlot { slot, val } = func.blocks[entry_idx].insts[i]
                && val == pv
                && seen_slots.insert(slot)
            {
                slots.push(slot);
            } else {
                prefix_ok = false;
                break;
            }
        }
        if prefix_ok {
            let mut direct_use_after_prefix = false;
            for (bi, blk) in func.blocks.iter().enumerate() {
                let start = if bi == entry_idx { n_params } else { 0 };
                for inst in &blk.insts[start..] {
                    if inst_operands_readonly(inst)
                        .iter()
                        .any(|r| param_set.contains(r))
                    {
                        direct_use_after_prefix = true;
                        break;
                    }
                }
                if match blk.term {
                    IrTerminator::Branch { cond, .. } => param_set.contains(&cond),
                    IrTerminator::Return(Some(r)) => param_set.contains(&r),
                    _ => false,
                } {
                    direct_use_after_prefix = true;
                }
                if direct_use_after_prefix {
                    break;
                }
            }
            if !direct_use_after_prefix {
                existing_param_slots = Some(slots);
            }
        }
    }

    let next_bid = func.blocks.iter().map(|b| b.id.0).max().unwrap_or(0) + 1;
    let loop_head_id = BlockId(next_bid);
    let reused_existing_slots = existing_param_slots.is_some();

    let (param_slots, loop_head_block) = if let Some(slots) = existing_param_slots {
        let rest_insts = func.blocks[entry_idx].insts.split_off(n_params);
        let orig_term = std::mem::replace(
            &mut func.blocks[entry_idx].term,
            IrTerminator::Jump(loop_head_id),
        );
        (
            slots,
            IrBlock {
                id: loop_head_id,
                label: format!("tco_head_{}", loop_head_id.0),
                insts: rest_insts,
                term: orig_term,
            },
        )
    } else {
        let mut slots = Vec::with_capacity(n_params);
        let mut init_stores = Vec::with_capacity(n_params);
        let mut head_loads = Vec::with_capacity(n_params);
        let mut param_remap: HashMap<VReg, VReg> = HashMap::new();
        for (i, &pv) in func.param_vregs.iter().enumerate() {
            let (pname, pty) = &func.params[i];
            let slot = SlotId(func.slots.len() as u32);
            func.slots.push((format!("__tco_param_{}", pname), *pty));
            slots.push(slot);
            init_stores.push(IrInst::StoreSlot { slot, val: pv });
            let cur_v = VReg(func.vreg_types.len() as u32);
            func.vreg_types.push(*pty);
            head_loads.push(IrInst::LoadSlot { dst: cur_v, slot });
            param_remap.insert(pv, cur_v);
        }
        let orig_entry_insts = std::mem::replace(&mut func.blocks[entry_idx].insts, init_stores);
        let orig_term = std::mem::replace(
            &mut func.blocks[entry_idx].term,
            IrTerminator::Jump(loop_head_id),
        );
        for (bi, blk) in func.blocks.iter_mut().enumerate() {
            if bi == entry_idx {
                continue;
            }
            for inst in &mut blk.insts {
                operands(inst, |r| {
                    if let Some(&mapped) = param_remap.get(r) {
                        *r = mapped;
                    }
                });
            }
            if let Some(r) = term_operand(&mut blk.term)
                && let Some(&mapped) = param_remap.get(r)
            {
                *r = mapped;
            }
        }
        let mut head_insts = head_loads;
        for mut inst in orig_entry_insts {
            operands(&mut inst, |r| {
                if let Some(&mapped) = param_remap.get(r) {
                    *r = mapped;
                }
            });
            head_insts.push(inst);
        }
        let mut head_term = orig_term;
        if let Some(r) = term_operand(&mut head_term)
            && let Some(&mapped) = param_remap.get(r)
        {
            *r = mapped;
        }
        (
            slots,
            IrBlock {
                id: loop_head_id,
                label: format!("tco_head_{}", loop_head_id.0),
                insts: head_insts,
                term: head_term,
            },
        )
    };

    let head_idx = entry_idx + 1;
    func.blocks.insert(head_idx, loop_head_block);

    let adjusted_sites: Vec<(usize, usize)> = tail_sites
        .into_iter()
        .map(|(bi, ii)| {
            if bi == entry_idx {
                let offset = if reused_existing_slots {
                    ii - n_params
                } else {
                    ii + n_params
                };
                (head_idx, offset)
            } else if bi >= head_idx {
                (bi + 1, ii)
            } else {
                (bi, ii)
            }
        })
        .collect();

    for (bi, call_idx) in adjusted_sites {
        let args = match &func.blocks[bi].insts[call_idx] {
            IrInst::Call { args, .. } => args.clone(),
            _ => continue,
        };
        func.blocks[bi].insts.truncate(call_idx);
        for (&slot, &arg_v) in param_slots.iter().zip(&args) {
            func.blocks[bi]
                .insts
                .push(IrInst::StoreSlot { slot, val: arg_v });
        }
        func.blocks[bi].term = IrTerminator::Jump(loop_head_id);
        report.tail_calls_looped += 1;
    }

    true
}

/// Promote every slot that is written exactly once in the entry block (and
/// never written anywhere else) directly to its SSA VReg.
fn promote_single_write_slots(func: &mut IrFunction) {
    let Some(entry_idx) = func.blocks.iter().position(|b| b.id == BlockId(0)) else {
        return;
    };
    let mut store_counts: HashMap<SlotId, usize> = HashMap::new();
    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
    }
    for block in &func.blocks {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
            }
            if let IrInst::StoreSlot { slot, .. } = *inst {
                *store_counts.entry(slot).or_insert(0) += 1;
            }
        }
    }

    let mut seen_load_before_store: HashSet<SlotId> = HashSet::new();
    let mut promoted: HashMap<SlotId, VReg> = HashMap::new();
    for inst in &func.blocks[entry_idx].insts {
        match *inst {
            IrInst::LoadSlot { slot, .. } if !promoted.contains_key(&slot) => {
                seen_load_before_store.insert(slot);
            }
            IrInst::StoreSlot { slot, val }
                if store_counts.get(&slot).copied() == Some(1)
                    && !seen_load_before_store.contains(&slot)
                    && def_counts.get(&val).copied().unwrap_or(0) <= 1 =>
            {
                promoted.insert(slot, val);
            }
            _ => {}
        }
    }
    if promoted.is_empty() {
        return;
    }

    for block in &mut func.blocks {
        for inst in &mut block.insts {
            match *inst {
                IrInst::StoreSlot { slot, .. } if promoted.contains_key(&slot) => {
                    *inst = IrInst::Nop;
                }
                IrInst::LoadSlot { dst, slot } => {
                    if let Some(&src) = promoted.get(&slot) {
                        *inst = IrInst::Copy { dst, src };
                    }
                }
                _ => {}
            }
        }
    }
}

fn find_recursive_functions(program: &IrProgram) -> HashSet<FuncId> {
    let mut edges: HashMap<FuncId, Vec<FuncId>> = HashMap::new();
    for func in &program.functions {
        let callees = edges.entry(func.id).or_default();
        for block in &func.blocks {
            for inst in &block.insts {
                if let IrInst::Call { func: callee, .. }
                | IrInst::CCallbackPtr { func: callee, .. } = *inst
                {
                    callees.push(callee);
                }
            }
        }
    }
    let mut recursive = HashSet::new();
    for func in &program.functions {
        let mut stack: Vec<FuncId> = edges.get(&func.id).cloned().unwrap_or_default();
        let mut visited = HashSet::new();
        while let Some(cur) = stack.pop() {
            if cur == func.id {
                recursive.insert(func.id);
                break;
            }
            if visited.insert(cur)
                && let Some(nexts) = edges.get(&cur)
            {
                stack.extend(nexts.iter().copied());
            }
        }
    }
    recursive
}

fn is_acyclic_cfg(func: &IrFunction) -> bool {
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return false;
    }
    for block in &func.blocks {
        for succ in successors(&block.term) {
            if !indices.contains_key(&succ) || succ == BlockId(0) {
                return false;
            }
        }
    }
    // 0 = unvisited, 1 = visiting, 2 = done
    let mut color = vec![0u8; func.blocks.len()];
    fn dfs(
        id: BlockId,
        func: &IrFunction,
        indices: &HashMap<BlockId, usize>,
        color: &mut [u8],
    ) -> bool {
        let Some(&idx) = indices.get(&id) else {
            return false;
        };
        if color[idx] == 1 {
            return false;
        }
        if color[idx] == 2 {
            return true;
        }
        color[idx] = 1;
        for succ in successors(&func.blocks[idx].term) {
            if !dfs(succ, func, indices, color) {
                return false;
            }
        }
        color[idx] = 2;
        true
    }
    dfs(BlockId(0), func, &indices, &mut color)
}

// Scalar replacement of aggregates (SROA): eliminate non-escaping AllocRecord
// allocations whose only uses are LoadField instructions.
fn scalar_replace_records(func: &mut IrFunction) -> bool {
    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
    }
    let mut records: HashMap<VReg, Vec<VReg>> = HashMap::new();
    for block in &func.blocks {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
            }
            if let IrInst::AllocRecord { dst, fields } = inst {
                records.insert(*dst, fields.clone());
            }
        }
    }
    if records.is_empty() {
        return false;
    }

    let mut escaping: HashSet<VReg> = HashSet::new();
    for (&dst, fields) in &records {
        if def_counts.get(&dst).copied().unwrap_or(0) != 1 {
            escaping.insert(dst);
            continue;
        }
        if fields
            .iter()
            .any(|f| def_counts.get(f).copied().unwrap_or(0) != 1)
        {
            escaping.insert(dst);
        }
    }

    for block in &mut func.blocks {
        for inst in &mut block.insts {
            if let IrInst::LoadField { ptr, field_idx, .. } = inst {
                if let Some(fields) = records.get(ptr)
                    && (*field_idx as usize) >= fields.len()
                {
                    escaping.insert(*ptr);
                }
                continue;
            }
            operands(inst, |r| {
                if records.contains_key(r) {
                    escaping.insert(*r);
                }
            });
        }
        match &block.term {
            IrTerminator::Branch { cond, .. } if records.contains_key(cond) => {
                escaping.insert(*cond);
            }
            IrTerminator::Return(Some(v)) if records.contains_key(v) => {
                escaping.insert(*v);
            }
            _ => {}
        }
    }

    records.retain(|dst, _| !escaping.contains(dst));
    if records.is_empty() {
        return false;
    }

    for block in &mut func.blocks {
        for inst in &mut block.insts {
            match inst {
                IrInst::AllocRecord { dst, .. } if records.contains_key(dst) => {
                    *inst = IrInst::Nop;
                }
                IrInst::LoadField {
                    dst,
                    ptr,
                    field_idx,
                } if records.contains_key(ptr) => {
                    let src = records[ptr][*field_idx as usize];
                    *inst = IrInst::Copy { dst: *dst, src };
                }
                _ => {}
            }
        }
    }
    true
}

/// Scalar replacement of non-escaping fixed lists (`ListNew`): eliminates heap
/// list allocations when every use (including through `Copy` and single-store
/// local slots) is only `ListLen`, in-range constant `AssertInBounds`, or
/// constant-index `ListGetOrDefault`.
fn scalar_replace_lists(func: &mut IrFunction, report: &mut OptimizationReport) -> bool {
    let n = func.blocks.len();
    if n == 0 {
        return false;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return false;
    }
    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_pos: HashMap<VReg, Option<(usize, usize)>> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    let mut slot_store_counts: HashMap<SlotId, usize> = HashMap::new();
    let mut slot_loads: HashMap<SlotId, Vec<(usize, usize)>> = HashMap::new();
    let mut lists: HashMap<VReg, Vec<VReg>> = HashMap::new();

    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_pos.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (i_idx, inst) in block.insts.iter().enumerate() {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_pos.insert(dst, Some((b_idx, i_idx)));
            }
            match inst {
                IrInst::ConstInt { dst, value } => {
                    const_ints.insert(*dst, *value);
                }
                IrInst::ListNew { dst, elems } => {
                    lists.insert(*dst, elems.clone());
                }
                IrInst::StoreSlot { slot, .. } => {
                    *slot_store_counts.entry(*slot).or_insert(0) += 1;
                }
                IrInst::LoadSlot { slot, .. } => {
                    slot_loads.entry(*slot).or_default().push((b_idx, i_idx));
                }
                _ => {}
            }
        }
    }
    if lists.is_empty() {
        return false;
    }

    // Keep only single-def ConstInt values and propagate through single-def Copy chains.
    const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
    loop {
        let mut added = false;
        for block in &func.blocks {
            for inst in &block.insts {
                if let IrInst::Copy { dst, src } = *inst
                    && def_counts.get(&dst) == Some(&1)
                    && !const_ints.contains_key(&dst)
                    && let Some(&val) = const_ints.get(&src)
                {
                    const_ints.insert(dst, val);
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
    }

    let dominates_pos = |pos: Option<(usize, usize)>, use_b: usize, use_i: usize| -> bool {
        match pos {
            None => true,
            Some((db, di)) => {
                if db == use_b {
                    di < use_i
                } else {
                    dom[use_b][db]
                }
            }
        }
    };

    let mut escaping: HashSet<VReg> = HashSet::new();
    for (&dst, elems) in &lists {
        if def_counts.get(&dst).copied().unwrap_or(0) != 1 {
            escaping.insert(dst);
            continue;
        }
        if elems
            .iter()
            .any(|e| def_counts.get(e).copied().unwrap_or(0) != 1)
        {
            escaping.insert(dst);
        }
    }

    // Track aliases of candidate lists through Copy and single-store dominating slots.
    let mut vreg_origin: HashMap<VReg, VReg> = lists
        .keys()
        .filter(|d| !escaping.contains(*d))
        .map(|&d| (d, d))
        .collect();
    let mut slot_origin: HashMap<SlotId, VReg> = HashMap::new();

    loop {
        let mut changed = false;
        for (b_idx, block) in func.blocks.iter().enumerate() {
            for (i_idx, inst) in block.insts.iter().enumerate() {
                match *inst {
                    IrInst::Copy { dst, src } => {
                        if let Some(&root) = vreg_origin.get(&src) {
                            if def_counts.get(&dst) == Some(&1) {
                                if vreg_origin.insert(dst, root) != Some(root) {
                                    changed = true;
                                }
                            } else {
                                escaping.insert(root);
                            }
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        if let Some(&root) = vreg_origin.get(&val) {
                            let single_dom_store = slot_store_counts.get(&slot) == Some(&1)
                                && slot_loads.get(&slot).is_none_or(|loads| {
                                    loads
                                        .iter()
                                        .all(|&(lb, li)| dominates_pos(Some((b_idx, i_idx)), lb, li))
                                });
                            if single_dom_store {
                                if slot_origin.insert(slot, root) != Some(root) {
                                    changed = true;
                                }
                            } else {
                                escaping.insert(root);
                            }
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if let Some(&root) = slot_origin.get(&slot) {
                            if def_counts.get(&dst) == Some(&1) {
                                if vreg_origin.insert(dst, root) != Some(root) {
                                    changed = true;
                                }
                            } else {
                                escaping.insert(root);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Inspect every use of every tracked list VReg across all instructions and terminators.
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (i_idx, inst) in block.insts.iter().enumerate() {
            match *inst {
                IrInst::ListLen { list, .. } if vreg_origin.contains_key(&list) => {}
                IrInst::AssertInBounds { list, idx, .. } if vreg_origin.contains_key(&list) => {
                    let root = vreg_origin[&list];
                    if let Some(&idx_root) = vreg_origin.get(&idx) {
                        escaping.insert(idx_root);
                        escaping.insert(root);
                    } else if !matches!(
                        const_ints.get(&idx),
                        Some(&k) if k >= 0 && (k as usize) < lists[&root].len()
                    ) {
                        escaping.insert(root);
                    }
                }
                IrInst::ListGetOrDefault {
                    list, idx, default, ..
                } if vreg_origin.contains_key(&list) => {
                    let root = vreg_origin[&list];
                    if let Some(&idx_root) = vreg_origin.get(&idx) {
                        escaping.insert(idx_root);
                        escaping.insert(root);
                    }
                    if let Some(&def_root) = vreg_origin.get(&default) {
                        escaping.insert(def_root);
                    }
                    match const_ints.get(&idx) {
                        Some(&k) => {
                            if k >= 0 && (k as usize) < lists[&root].len() {
                                let elem = lists[&root][k as usize];
                                let elem_pos = def_pos.get(&elem).copied().flatten();
                                if !dominates_pos(elem_pos, b_idx, i_idx) {
                                    escaping.insert(root);
                                }
                            }
                        }
                        None => {
                            escaping.insert(root);
                        }
                    }
                }
                IrInst::ListGet { list, idx, .. } if vreg_origin.contains_key(&list) => {
                    let root = vreg_origin[&list];
                    if let Some(&idx_root) = vreg_origin.get(&idx) {
                        escaping.insert(idx_root);
                        escaping.insert(root);
                    }
                    match const_ints.get(&idx) {
                        Some(&k) if k >= 0 && (k as usize) < lists[&root].len() => {
                            let elem = lists[&root][k as usize];
                            let elem_pos = def_pos.get(&elem).copied().flatten();
                            if !dominates_pos(elem_pos, b_idx, i_idx) {
                                escaping.insert(root);
                            }
                        }
                        _ => {
                            escaping.insert(root);
                        }
                    }
                }
                IrInst::ListGet { list, idx, .. } if vreg_origin.contains_key(&list) => {
                    let root = vreg_origin[&list];
                    if let Some(&idx_root) = vreg_origin.get(&idx) {
                        escaping.insert(idx_root);
                        escaping.insert(root);
                    }
                    match const_ints.get(&idx) {
                        Some(&k) if k >= 0 && (k as usize) < lists[&root].len() => {
                            let elem = lists[&root][k as usize];
                            let elem_pos = def_pos.get(&elem).copied().flatten();
                            if !dominates_pos(elem_pos, b_idx, i_idx) {
                                escaping.insert(root);
                            }
                        }
                        _ => {
                            escaping.insert(root);
                        }
                    }
                }
                IrInst::Copy { dst, src } if vreg_origin.contains_key(&src) => {
                    let root = vreg_origin[&src];
                    if vreg_origin.get(&dst) != Some(&root) {
                        escaping.insert(root);
                    }
                }
                IrInst::StoreSlot { slot, val } if vreg_origin.contains_key(&val) => {
                    let root = vreg_origin[&val];
                    if slot_origin.get(&slot) != Some(&root) {
                        escaping.insert(root);
                    }
                }
                _ => {
                    for r in inst_operands_readonly(inst) {
                        if let Some(&root) = vreg_origin.get(&r) {
                            escaping.insert(root);
                        }
                    }
                }
            }
        }
        match block.term {
            IrTerminator::Branch { cond, .. } => {
                if let Some(&root) = vreg_origin.get(&cond) {
                    escaping.insert(root);
                }
            }
            IrTerminator::Return(Some(v)) => {
                if let Some(&root) = vreg_origin.get(&v) {
                    escaping.insert(root);
                }
            }
            _ => {}
        }
    }

    lists.retain(|dst, _| !escaping.contains(dst));
    if lists.is_empty() {
        return false;
    }

    for block in &mut func.blocks {
        for inst in &mut block.insts {
            match *inst {
                IrInst::ListNew { dst, .. } if lists.contains_key(&dst) => {
                    *inst = IrInst::Nop;
                }
                IrInst::ListLen { dst, list }
                    if vreg_origin
                        .get(&list)
                        .is_some_and(|r| lists.contains_key(r)) =>
                {
                    let root = vreg_origin[&list];
                    *inst = IrInst::ConstInt {
                        dst,
                        value: lists[&root].len() as i64,
                    };
                }
                IrInst::AssertInBounds { list, .. }
                    if vreg_origin
                        .get(&list)
                        .is_some_and(|r| lists.contains_key(r)) =>
                {
                    *inst = IrInst::Nop;
                }
                IrInst::ListGetOrDefault {
                    dst,
                    list,
                    idx,
                    default,
                } if vreg_origin
                    .get(&list)
                    .is_some_and(|r| lists.contains_key(r)) =>
                {
                    let root = vreg_origin[&list];
                    let k = const_ints[&idx];
                    let src = if k >= 0 && (k as usize) < lists[&root].len() {
                        lists[&root][k as usize]
                    } else {
                        default
                    };
                    *inst = IrInst::Copy { dst, src };
                }
                IrInst::ListGet { dst, list, idx }
                    if vreg_origin
                        .get(&list)
                        .is_some_and(|r| lists.contains_key(r)) =>
                {
                    let root = vreg_origin[&list];
                    let k = const_ints[&idx];
                    if k >= 0 && (k as usize) < lists[&root].len() {
                        let src = lists[&root][k as usize];
                        *inst = IrInst::Copy { dst, src };
                    }
                }
                IrInst::StoreSlot { slot, .. }
                    if slot_origin
                        .get(&slot)
                        .is_some_and(|r| lists.contains_key(r)) =>
                {
                    *inst = IrInst::Nop;
                }
                IrInst::LoadSlot { slot, .. }
                    if slot_origin
                        .get(&slot)
                        .is_some_and(|r| lists.contains_key(r)) =>
                {
                    *inst = IrInst::Nop;
                }
                IrInst::Copy { dst, .. }
                    if vreg_origin
                        .get(&dst)
                        .is_some_and(|r| lists.contains_key(r)) =>
                {
                    *inst = IrInst::Nop;
                }
                _ => {}
            }
        }
    }

    report.lists_scalar_replaced += lists.len();
    true
}

fn preserves_arena_boundary(func: &IrFunction) -> bool {
    if !matches!(
        func.return_type,
        IrType::Int | IrType::Float | IrType::Bool | IrType::Void
    ) {
        return false;
    }
    func.blocks.iter().any(|b| {
        b.insts.iter().any(|inst| {
            matches!(
                inst,
                IrInst::AllocRecord { .. }
                    | IrInst::ListNew { .. }
                    | IrInst::IntToStr { .. }
                    | IrInst::FloatToStr { .. }
                    | IrInst::StrConcat { .. }
                    | IrInst::FileRead { .. }
                    | IrInst::AllocCap { .. }
                    | IrInst::ListTake { .. }
                    | IrInst::MapNew { .. }
                    | IrInst::MapSet { .. }
            )
        })
    })
}

fn is_inline_candidate(
    func: &IrFunction,
    entry: Option<FuncId>,
    recursive: &HashSet<FuncId>,
) -> bool {
    if Some(func.id) == entry
        || recursive.contains(&func.id)
        || preserves_arena_boundary(func)
        || func.params.len() != func.param_vregs.len()
        || func.blocks.is_empty()
        || func.blocks[0].id != BlockId(0)
    {
        return false;
    }
    let param_set: HashSet<VReg> = func.param_vregs.iter().copied().collect();
    for block in &func.blocks {
        for inst in &block.insts {
            if let Some(dst) = inst.dst()
                && param_set.contains(&dst)
            {
                return false;
            }
        }
    }
    if func.blocks.len() == 1 {
        let limit = if func.is_handler_thunk { 36 } else { 24 };
        return func.blocks[0].insts.len() <= limit
            && matches!(func.blocks[0].term, IrTerminator::Return(_));
    }
    if (func.hints.is_pure || func.is_handler_thunk) && func.blocks.len() <= 4 {
        let total_insts: usize = func.blocks.iter().map(|b| b.insts.len()).sum();
        let has_cap_call = func.blocks.iter().any(|b| {
            b.insts
                .iter()
                .any(|i| matches!(i, IrInst::CallCap { .. } | IrInst::AllocCap { .. }))
        });
        return total_insts <= 32 && !has_cap_call && is_acyclic_cfg(func);
    }
    false
}

/// Small pure leaf functions with loops (such as counted or tail-converted sums)
/// are eligible for inlining ONLY at call sites where every argument is a
/// compile-time constant, unlocking constant-bound loop folding in Phase 3.
fn is_const_arg_inline_candidate(
    func: &IrFunction,
    entry: Option<FuncId>,
    recursive: &HashSet<FuncId>,
) -> bool {
    if !func.hints.is_pure
        || func.is_handler_thunk
        || Some(func.id) == entry
        || recursive.contains(&func.id)
        || preserves_arena_boundary(func)
        || func.params.is_empty()
        || func.params.len() != func.param_vregs.len()
        || func.blocks.is_empty()
        || func.blocks[0].id != BlockId(0)
        || func.blocks.len() > 6
    {
        return false;
    }
    let param_set: HashSet<VReg> = func.param_vregs.iter().copied().collect();
    let mut total_insts = 0usize;
    for block in &func.blocks {
        total_insts += block.insts.len();
        for inst in &block.insts {
            if matches!(inst, IrInst::Call { .. }) {
                return false;
            }
            if let Some(dst) = inst.dst()
                && param_set.contains(&dst)
            {
                return false;
            }
        }
    }
    total_insts <= 32
}

fn remap_inst(
    inst: &IrInst,
    remap_vreg: &mut impl FnMut(VReg) -> VReg,
    remap_slot: &mut impl FnMut(SlotId) -> SlotId,
) -> IrInst {
    use IrInst::*;
    match inst {
        ConstInt { dst, value } => ConstInt {
            dst: remap_vreg(*dst),
            value: *value,
        },
        ConstFloat { dst, bits } => ConstFloat {
            dst: remap_vreg(*dst),
            bits: *bits,
        },
        ConstBool { dst, value } => ConstBool {
            dst: remap_vreg(*dst),
            value: *value,
        },
        ConstStr { dst, str_id } => ConstStr {
            dst: remap_vreg(*dst),
            str_id: *str_id,
        },
        Copy { dst, src } => Copy {
            dst: remap_vreg(*dst),
            src: remap_vreg(*src),
        },
        BitcastFloatToInt { dst, src } => BitcastFloatToInt {
            dst: remap_vreg(*dst),
            src: remap_vreg(*src),
        },
        BitcastIntToFloat { dst, src } => BitcastIntToFloat {
            dst: remap_vreg(*dst),
            src: remap_vreg(*src),
        },
        Select {
            dst,
            cond,
            then_val,
            else_val,
        } => Select {
            dst: remap_vreg(*dst),
            cond: remap_vreg(*cond),
            then_val: remap_vreg(*then_val),
            else_val: remap_vreg(*else_val),
        },
        LoadSlot { dst, slot } => LoadSlot {
            dst: remap_vreg(*dst),
            slot: remap_slot(*slot),
        },
        StoreSlot { slot, val } => StoreSlot {
            slot: remap_slot(*slot),
            val: remap_vreg(*val),
        },
        BinOp { dst, op, lhs, rhs } => BinOp {
            dst: remap_vreg(*dst),
            op: *op,
            lhs: remap_vreg(*lhs),
            rhs: remap_vreg(*rhs),
        },
        UnaryOp { dst, op, src } => UnaryOp {
            dst: remap_vreg(*dst),
            op: *op,
            src: remap_vreg(*src),
        },
        Clamp {
            dst,
            val,
            low,
            high,
        } => Clamp {
            dst: remap_vreg(*dst),
            val: remap_vreg(*val),
            low: remap_vreg(*low),
            high: remap_vreg(*high),
        },
        PercentRound {
            dst,
            val,
            rate,
            subtract,
        } => PercentRound {
            dst: remap_vreg(*dst),
            val: remap_vreg(*val),
            rate: remap_vreg(*rate),
            subtract: *subtract,
        },
        AssertNonZero { val, reason } => AssertNonZero {
            val: remap_vreg(*val),
            reason: reason.clone(),
        },
        AssertInBounds { list, idx, reason } => AssertInBounds {
            list: remap_vreg(*list),
            idx: remap_vreg(*idx),
            reason: reason.clone(),
        },
        IntToStr { dst, val } => IntToStr {
            dst: remap_vreg(*dst),
            val: remap_vreg(*val),
        },
        FloatToStr { dst, val } => FloatToStr {
            dst: remap_vreg(*dst),
            val: remap_vreg(*val),
        },
        BoolToStr { dst, val } => BoolToStr {
            dst: remap_vreg(*dst),
            val: remap_vreg(*val),
        },
        StrConcat { dst, lhs, rhs } => StrConcat {
            dst: remap_vreg(*dst),
            lhs: remap_vreg(*lhs),
            rhs: remap_vreg(*rhs),
        },
        StrContains {
            dst,
            haystack,
            needle,
        } => StrContains {
            dst: remap_vreg(*dst),
            haystack: remap_vreg(*haystack),
            needle: remap_vreg(*needle),
        },
        Print { val } => Print {
            val: remap_vreg(*val),
        },
        FileRead { dst, path } => FileRead {
            dst: remap_vreg(*dst),
            path: remap_vreg(*path),
        },
        FileWrite { path, content } => FileWrite {
            path: remap_vreg(*path),
            content: remap_vreg(*content),
        },
        ClockMs { dst } => ClockMs {
            dst: remap_vreg(*dst),
        },
        TcpServeHttpOnce { dst, port, body } => TcpServeHttpOnce {
            dst: remap_vreg(*dst),
            port: remap_vreg(*port),
            body: remap_vreg(*body),
        },
        AllocRecord { dst, fields } => AllocRecord {
            dst: remap_vreg(*dst),
            fields: fields.iter().map(|&r| remap_vreg(r)).collect(),
        },
        LoadField {
            dst,
            ptr,
            field_idx,
        } => LoadField {
            dst: remap_vreg(*dst),
            ptr: remap_vreg(*ptr),
            field_idx: *field_idx,
        },
        ListNew { dst, elems } => ListNew {
            dst: remap_vreg(*dst),
            elems: elems.iter().map(|&r| remap_vreg(r)).collect(),
        },
        ListLen { dst, list } => ListLen {
            dst: remap_vreg(*dst),
            list: remap_vreg(*list),
        },
        ListAppend { list, val } => ListAppend {
            list: remap_vreg(*list),
            val: remap_vreg(*val),
        },
        ListGetOrDefault {
            dst,
            list,
            idx,
            default,
        } => ListGetOrDefault {
            dst: remap_vreg(*dst),
            list: remap_vreg(*list),
            idx: remap_vreg(*idx),
            default: remap_vreg(*default),
        },
        ListGet { dst, list, idx } => ListGet {
            dst: remap_vreg(*dst),
            list: remap_vreg(*list),
            idx: remap_vreg(*idx),
        },
        ListSet { list, idx, val } => ListSet {
            list: remap_vreg(*list),
            idx: remap_vreg(*idx),
            val: remap_vreg(*val),
        },
        ListTake { dst, list, count } => ListTake {
            dst: remap_vreg(*dst),
            list: remap_vreg(*list),
            count: remap_vreg(*count),
        },
        ListSum {
            dst,
            list,
            is_float,
            associative,
        } => ListSum {
            dst: remap_vreg(*dst),
            list: remap_vreg(*list),
            is_float: *is_float,
            associative: *associative,
        },
        ListDot {
            dst,
            lhs,
            rhs,
            len,
            is_float,
            associative,
        } => ListDot {
            dst: remap_vreg(*dst),
            lhs: remap_vreg(*lhs),
            rhs: remap_vreg(*rhs),
            len: remap_vreg(*len),
            is_float: *is_float,
            associative: *associative,
        },
        ListWeightedSum { dst, terms, len } => ListWeightedSum {
            dst: remap_vreg(*dst),
            terms: terms.iter().map(|&(l, w)| (remap_vreg(l), w)).collect(),
            len: remap_vreg(*len),
        },
        MatMulSum {
            dst,
            a,
            b,
            rows,
            inner,
            cols,
        } => MatMulSum {
            dst: remap_vreg(*dst),
            a: remap_vreg(*a),
            b: remap_vreg(*b),
            rows: remap_vreg(*rows),
            inner: remap_vreg(*inner),
            cols: remap_vreg(*cols),
        },
        SimdFloatBatch {
            dst,
            chains,
            steps,
            inputs,
            num_regs,
            init_ops,
            body_ops,
            result_reg,
        } => SimdFloatBatch {
            dst: remap_vreg(*dst),
            chains: remap_vreg(*chains),
            steps: remap_vreg(*steps),
            inputs: inputs.iter().map(|&r| remap_vreg(r)).collect(),
            num_regs: *num_regs,
            init_ops: init_ops.clone(),
            body_ops: body_ops.clone(),
            result_reg: *result_reg,
        },
        CoupledModSum {
            dst,
            modulus,
            steps,
            lanes,
        } => CoupledModSum {
            dst: remap_vreg(*dst),
            modulus: *modulus,
            steps: remap_vreg(*steps),
            lanes: lanes
                .iter()
                .map(|l| crate::ir::CoupledModLane {
                    init: remap_vreg(l.init),
                    ..l.clone()
                })
                .collect(),
        },
        MapNew { dst, key_is_str } => MapNew {
            dst: remap_vreg(*dst),
            key_is_str: *key_is_str,
        },
        MapSet {
            map,
            key,
            val,
            key_is_str,
        } => MapSet {
            map: remap_vreg(*map),
            key: remap_vreg(*key),
            val: remap_vreg(*val),
            key_is_str: *key_is_str,
        },
        MapGetOrDefault {
            dst,
            map,
            key,
            default,
            key_is_str,
        } => MapGetOrDefault {
            dst: remap_vreg(*dst),
            map: remap_vreg(*map),
            key: remap_vreg(*key),
            default: remap_vreg(*default),
            key_is_str: *key_is_str,
        },
        MapHas {
            dst,
            map,
            key,
            key_is_str,
        } => MapHas {
            dst: remap_vreg(*dst),
            map: remap_vreg(*map),
            key: remap_vreg(*key),
            key_is_str: *key_is_str,
        },
        MapRemove {
            map,
            key,
            key_is_str,
        } => MapRemove {
            map: remap_vreg(*map),
            key: remap_vreg(*key),
            key_is_str: *key_is_str,
        },
        MapLen { dst, map } => MapLen {
            dst: remap_vreg(*dst),
            map: remap_vreg(*map),
        },
        ModLinearSum {
            dst,
            init,
            mul,
            add,
            modulus,
            steps,
        } => ModLinearSum {
            dst: remap_vreg(*dst),
            init: remap_vreg(*init),
            mul: *mul,
            add: *add,
            modulus: *modulus,
            steps: remap_vreg(*steps),
        },
        AllocCap { dst, methods } => AllocCap {
            dst: remap_vreg(*dst),
            methods: methods
                .iter()
                .map(|(fid, caps)| (*fid, caps.iter().map(|&r| remap_vreg(r)).collect()))
                .collect(),
        },
        Call { dst, func, args } => Call {
            dst: dst.map(&mut *remap_vreg),
            func: *func,
            args: args.iter().map(|&r| remap_vreg(r)).collect(),
        },
        CallCap {
            dst,
            cap,
            method_idx,
            args,
        } => CallCap {
            dst: dst.map(&mut *remap_vreg),
            cap: remap_vreg(*cap),
            method_idx: *method_idx,
            args: args.iter().map(|&r| remap_vreg(r)).collect(),
        },
        CCall {
            dst,
            library,
            symbol,
            arg_types,
            ret_type,
            c_arg_types,
            c_ret_type,
            variadic_fixed,
            args,
        } => CCall {
            dst: dst.map(&mut *remap_vreg),
            library: library.clone(),
            symbol: symbol.clone(),
            arg_types: arg_types.clone(),
            ret_type: *ret_type,
            c_arg_types: c_arg_types.clone(),
            c_ret_type: c_ret_type.clone(),
            variadic_fixed: *variadic_fixed,
            args: args.iter().map(|&r| remap_vreg(r)).collect(),
        },
        CCallbackPtr {
            dst,
            func,
            param_types,
            ret_type,
        } => CCallbackPtr {
            dst: remap_vreg(*dst),
            func: *func,
            param_types: param_types.clone(),
            ret_type: ret_type.clone(),
        },
        CMemRead { dst, ptr, width } => CMemRead {
            dst: remap_vreg(*dst),
            ptr: remap_vreg(*ptr),
            width: *width,
        },
        CMemWrite { ptr, val, width } => CMemWrite {
            ptr: remap_vreg(*ptr),
            val: remap_vreg(*val),
            width: *width,
        },
        CReadCStr { dst, ptr } => CReadCStr {
            dst: remap_vreg(*dst),
            ptr: remap_vreg(*ptr),
        },
        HostStdCall {
            dst,
            module,
            func,
            arg_kinds,
            ret_kind,
            args,
        } => HostStdCall {
            dst: dst.map(&mut *remap_vreg),
            module: module.clone(),
            func: func.clone(),
            arg_kinds: arg_kinds.clone(),
            ret_kind: *ret_kind,
            args: args.iter().map(|&r| remap_vreg(r)).collect(),
        },
        Nop => Nop,
    }
}

fn inline_call_in_caller(
    caller: &mut IrFunction,
    block_idx: usize,
    call_idx: usize,
    callee: &IrFunction,
) -> bool {
    let (call_dst, call_args) = match &caller.blocks[block_idx].insts[call_idx] {
        IrInst::Call { dst, args, .. } => (*dst, args.clone()),
        _ => return false,
    };
    if call_args.len() != callee.param_vregs.len() {
        return false;
    }
    if call_dst.is_some()
        && callee
            .blocks
            .iter()
            .any(|b| matches!(b.term, IrTerminator::Return(None)))
    {
        return false;
    }

    let mut vreg_map: HashMap<VReg, VReg> = HashMap::new();
    for (&param_vreg, &arg_vreg) in callee.param_vregs.iter().zip(&call_args) {
        vreg_map.insert(param_vreg, arg_vreg);
    }
    let mut slot_map: HashMap<SlotId, SlotId> = HashMap::new();

    if callee.blocks.len() == 1 {
        let mut spliced = Vec::with_capacity(callee.blocks[0].insts.len() + 1);
        for inst in &callee.blocks[0].insts {
            let mapped = remap_inst(
                inst,
                &mut |v| {
                    *vreg_map.entry(v).or_insert_with(|| {
                        let ty = callee
                            .vreg_types
                            .get(v.0 as usize)
                            .copied()
                            .unwrap_or(IrType::Int);
                        let fresh = VReg(caller.vreg_types.len() as u32);
                        caller.vreg_types.push(ty);
                        fresh
                    })
                },
                &mut |s| {
                    *slot_map.entry(s).or_insert_with(|| {
                        let (sname, sty) = callee
                            .slots
                            .get(s.0 as usize)
                            .cloned()
                            .unwrap_or_else(|| (format!("slot_{}", s.0), IrType::Int));
                        let fresh = SlotId(caller.slots.len() as u32);
                        caller
                            .slots
                            .push((format!("__inl_{}_{}", callee.name, sname), sty));
                        fresh
                    })
                },
            );
            spliced.push(mapped);
        }
        if let (Some(dst), &IrTerminator::Return(Some(ret_v))) = (call_dst, &callee.blocks[0].term) {
            let mapped_ret = *vreg_map.entry(ret_v).or_insert_with(|| {
                let ty = callee
                    .vreg_types
                    .get(ret_v.0 as usize)
                    .copied()
                    .unwrap_or(IrType::Int);
                let fresh = VReg(caller.vreg_types.len() as u32);
                caller.vreg_types.push(ty);
                fresh
            });
            spliced.push(IrInst::Copy {
                dst,
                src: mapped_ret,
            });
        }
        caller.blocks[block_idx]
            .insts
            .splice(call_idx..=call_idx, spliced);
        return true;
    }

    // Multi-block acyclic pure callee: split caller block and route all returns to cont_bb.
    let mut next_block_id = caller.blocks.iter().map(|b| b.id.0).max().unwrap_or(0) + 1;
    let cont_bb = BlockId(next_block_id);
    next_block_id += 1;

    let res_slot = call_dst.map(|_| {
        let fresh = SlotId(caller.slots.len() as u32);
        caller
            .slots
            .push((format!("__inl_res_{}", callee.name), callee.return_type));
        fresh
    });

    let mut block_map: HashMap<BlockId, BlockId> = HashMap::new();
    for cb in &callee.blocks {
        if cb.id != BlockId(0) {
            block_map.insert(cb.id, BlockId(next_block_id));
            next_block_id += 1;
        }
    }

    let mut after_insts = caller.blocks[block_idx].insts.split_off(call_idx + 1);
    caller.blocks[block_idx].insts.pop(); // remove the Call instruction
    let orig_term = caller.blocks[block_idx].term.clone();

    let mut cont_insts = Vec::with_capacity(after_insts.len() + 1);
    if let (Some(dst), Some(slot)) = (call_dst, res_slot) {
        cont_insts.push(IrInst::LoadSlot { dst, slot });
    }
    cont_insts.append(&mut after_insts);

    let mut new_blocks = Vec::with_capacity(callee.blocks.len());
    for cb in &callee.blocks {
        let mut mapped_insts = Vec::with_capacity(cb.insts.len() + 1);
        for inst in &cb.insts {
            let mapped = remap_inst(
                inst,
                &mut |v| {
                    *vreg_map.entry(v).or_insert_with(|| {
                        let ty = callee
                            .vreg_types
                            .get(v.0 as usize)
                            .copied()
                            .unwrap_or(IrType::Int);
                        let fresh = VReg(caller.vreg_types.len() as u32);
                        caller.vreg_types.push(ty);
                        fresh
                    })
                },
                &mut |s| {
                    *slot_map.entry(s).or_insert_with(|| {
                        let (sname, sty) = callee
                            .slots
                            .get(s.0 as usize)
                            .cloned()
                            .unwrap_or_else(|| (format!("slot_{}", s.0), IrType::Int));
                        let fresh = SlotId(caller.slots.len() as u32);
                        caller
                            .slots
                            .push((format!("__inl_{}_{}", callee.name, sname), sty));
                        fresh
                    })
                },
            );
            mapped_insts.push(mapped);
        }
        let mapped_term = match &cb.term {
            IrTerminator::Jump(target) => IrTerminator::Jump(block_map[target]),
            IrTerminator::Branch {
                cond,
                then_bb,
                else_bb,
            } => {
                let mapped_cond = *vreg_map.entry(*cond).or_insert_with(|| {
                    let ty = callee
                        .vreg_types
                        .get(cond.0 as usize)
                        .copied()
                        .unwrap_or(IrType::Bool);
                    let fresh = VReg(caller.vreg_types.len() as u32);
                    caller.vreg_types.push(ty);
                    fresh
                });
                IrTerminator::Branch {
                    cond: mapped_cond,
                    then_bb: block_map[then_bb],
                    else_bb: block_map[else_bb],
                }
            }
            IrTerminator::Return(ret_opt) => {
                if let (Some(slot), Some(ret_v)) = (res_slot, *ret_opt) {
                    let mapped_ret = *vreg_map.entry(ret_v).or_insert_with(|| {
                        let ty = callee
                            .vreg_types
                            .get(ret_v.0 as usize)
                            .copied()
                            .unwrap_or(IrType::Int);
                        let fresh = VReg(caller.vreg_types.len() as u32);
                        caller.vreg_types.push(ty);
                        fresh
                    });
                    mapped_insts.push(IrInst::StoreSlot {
                        slot,
                        val: mapped_ret,
                    });
                }
                IrTerminator::Jump(cont_bb)
            }
            IrTerminator::Trap(msg) => IrTerminator::Trap(msg.clone()),
        };

        if cb.id == BlockId(0) {
            caller.blocks[block_idx].insts.extend(mapped_insts);
            caller.blocks[block_idx].term = mapped_term;
        } else {
            new_blocks.push(IrBlock {
                id: block_map[&cb.id],
                label: format!("inl_{}_{}", callee.name, cb.label),
                insts: mapped_insts,
                term: mapped_term,
            });
        }
    }
    new_blocks.push(IrBlock {
        id: cont_bb,
        label: format!("inl_{}_cont", callee.name),
        insts: cont_insts,
        term: orig_term,
    });
    caller.blocks.extend(new_blocks);
    true
}

fn inline_functions(
    program: &mut IrProgram,
    excluded: &HashSet<FuncId>,
    report: &mut OptimizationReport,
) -> HashSet<FuncId> {
    let recursive = find_recursive_functions(program);
    let candidates: HashMap<FuncId, IrFunction> = program
        .functions
        .iter()
        .filter(|f| {
            !excluded.contains(&f.id) && is_inline_candidate(f, program.entry, &recursive)
        })
        .map(|f| (f.id, f.clone()))
        .collect();
    let mut call_counts: HashMap<FuncId, usize> = HashMap::new();
    for f in &program.functions {
        for b in &f.blocks {
            for inst in &b.insts {
                if let IrInst::Call { func, .. } = *inst {
                    *call_counts.entry(func).or_insert(0) += 1;
                } else if let IrInst::CCallbackPtr { func, .. } = *inst {
                    *call_counts.entry(func).or_insert(0) += 2;
                }
            }
        }
    }
    let const_arg_candidates: HashMap<FuncId, IrFunction> = program
        .functions
        .iter()
        .filter(|f| {
            !excluded.contains(&f.id)
                && !candidates.contains_key(&f.id)
                && call_counts.get(&f.id).copied().unwrap_or(0) == 1
                && is_const_arg_inline_candidate(f, program.entry, &recursive)
        })
        .map(|f| (f.id, f.clone()))
        .collect();
    if candidates.is_empty() && const_arg_candidates.is_empty() {
        return HashSet::new();
    }

    let mut modified = HashSet::new();
    for caller in &mut program.functions {
        let mut const_vregs: HashSet<VReg> = HashSet::new();
        for b in &caller.blocks {
            for inst in &b.insts {
                if let IrInst::ConstInt { dst, .. } | IrInst::ConstBool { dst, .. } = *inst {
                    const_vregs.insert(dst);
                }
            }
        }
        let mut inlined_here = 0usize;
        let mut caller_insts: usize = caller.blocks.iter().map(|b| b.insts.len()).sum();
        let mut block_idx = 0;
        while block_idx < caller.blocks.len() && inlined_here < 32 && caller_insts < 1024 {
            let mut inst_idx = 0;
            while inst_idx < caller.blocks[block_idx].insts.len()
                && inlined_here < 32
                && caller_insts < 1024
            {
                let call_site = match &caller.blocks[block_idx].insts[inst_idx] {
                    IrInst::Call { func, args, .. } if *func != caller.id => {
                        let all_const =
                            !args.is_empty() && args.iter().all(|a| const_vregs.contains(a));
                        Some((*func, all_const))
                    }
                    _ => None,
                };
                if let Some((callee_id, all_const)) = call_site
                    && let Some(callee) = candidates
                        .get(&callee_id)
                        .or_else(|| all_const.then(|| const_arg_candidates.get(&callee_id)).flatten())
                {
                    let callee_size: usize = callee.blocks.iter().map(|b| b.insts.len()).sum();
                    if caller_insts + callee_size <= 1024
                        && inline_call_in_caller(caller, block_idx, inst_idx, callee)
                    {
                        report.functions_inlined += 1;
                        inlined_here += 1;
                        caller_insts += callee_size;
                        modified.insert(caller.id);
                        if callee.blocks.len() > 1 {
                            // Caller block was split; continuation block was appended and
                            // will be visited later by the outer block loop.
                            break;
                        }
                        // Re-check from inst_idx so chained calls inside spliced code can inline.
                        continue;
                    }
                }
                inst_idx += 1;
            }
            block_idx += 1;
        }
    }
    modified
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Value {
    Int(Term),
    Bool(Formula),
    ListLength(Term),
}

// Name compound expressions once. Expanding an SSA chain like x = x + x
// directly into a tree would duplicate the entire previous term at each step.
#[derive(Clone)]
struct Context {
    facts: Vec<Formula>,
    names: HashMap<Value, Value>,
}

impl Context {
    fn bind(&mut self, value: Value) -> Value {
        use Value::*;
        if let Some(name) = self.names.get(&value) {
            return name.clone();
        }
        // '$' cannot appear in Clarity identifiers. The solver infers the
        // auxiliary's sort from its defining equality.
        let name = format!("$ir{}", self.names.len());
        let var = match &value {
            Int(t) => {
                let var = Term::Var(name);
                self.facts.push(Formula::Eq(var.clone(), t.clone()));
                Int(var)
            }
            Bool(f) => {
                let var = Formula::BoolVar(name);
                self.facts
                    .push(Formula::Iff(var.clone().into(), f.clone().into()));
                Bool(var)
            }
            ListLength(_) => unreachable!(),
        };
        self.names.insert(value, var.clone());
        var
    }
}

#[derive(Clone, Default)]
struct State {
    regs: HashMap<VReg, Value>,
    slots: HashMap<SlotId, VReg>,
    depth: HashMap<VReg, u8>,
}

const ZERO: Term = Term::IntConst(0);
const MIN: Term = Term::IntConst(i64::MIN as i128);
const MAX: Term = Term::IntConst(i64::MAX as i128);

fn assumptions(func: &IrFunction) -> Context {
    let mut facts = func.hints.preconditions.clone();
    for (name, ty) in &func.params {
        if *ty == IrType::Int {
            let var = Term::Var(name.clone());
            facts.push(Formula::Gte(var.clone(), MIN));
            facts.push(Formula::Lte(var, MAX));
        }
    }
    Context {
        facts,
        names: HashMap::new(),
    }
}

// A sum, difference or negation crosses at most one signed word boundary.
// Keep these linear so dvc4 can reason about e.g. a divisor of x + 1.
fn signed_sum(value: Term) -> Term {
    let adjustment = Term::Ite(
        Formula::Gt(value.clone(), MAX).into(),
        Term::IntConst(-(1 << 64)).into(),
        Term::Ite(
            Formula::Lt(value.clone(), MIN).into(),
            Term::IntConst(1 << 64).into(),
            ZERO.into(),
        )
        .into(),
    );
    Term::Add(value.into(), adjustment.into())
}

// dvc4 models mathematical integers and truncating remainder. Reduce before
// shifting into a positive range so even the product of two i64s fits i128.
fn word(value: Term) -> Term {
    let width = Term::IntConst(1 << 64);
    let rem = Term::Mod(value.into(), width.clone().into());
    let positive = Term::Add(rem.into(), Term::IntConst(3 << 63).into());
    Term::Add(Term::Mod(positive.into(), width.into()).into(), MIN.into())
}

impl State {
    fn inputs(func: &IrFunction, source: &IrFunction) -> Self {
        let mut state = Self::default();
        for (&reg, (name, ty)) in func.param_vregs.iter().zip(&source.params) {
            let value = match ty {
                IrType::Int => Value::Int(Term::Var(name.clone())),
                IrType::Bool => Value::Bool(Formula::BoolVar(name.clone())),
                IrType::Ptr if source.hints.vars.get(name) == Some(&VarSort::Array) => {
                    Value::ListLength(Term::Len(Term::Var(name.clone()).into()))
                }
                _ => continue,
            };
            state.regs.insert(reg, value);
        }
        state
    }

    fn int(&self, reg: VReg) -> Option<Term> {
        match self.regs.get(&reg)? {
            Value::Int(t) => Some(t.clone()),
            _ => None,
        }
    }

    fn boolean(&self, reg: VReg) -> Option<Formula> {
        match self.regs.get(&reg)? {
            Value::Bool(f) => Some(f.clone()),
            _ => None,
        }
    }

    fn length(&self, reg: VReg) -> Option<Term> {
        match self.regs.get(&reg)? {
            Value::ListLength(t) => Some(t.clone()),
            _ => None,
        }
    }

    fn forget_lists(&mut self) {
        self.regs.retain(|_, v| !matches!(v, Value::ListLength(_)));
    }

    fn binary(&self, op: IrBinOp, lhs: VReg, rhs: VReg) -> Option<Value> {
        use IrBinOp::*;
        use Value::*;
        if let Some(a) = self.boolean(lhs) {
            let b = self.boolean(rhs)?;
            return Some(Bool(match op {
                And => Formula::And(vec![a, b]),
                Or => Formula::Or(vec![a, b]),
                Eq => Formula::Iff(a.into(), b.into()),
                Neq => Formula::Not(Formula::Iff(a.into(), b.into()).into()),
                _ => return None,
            }));
        }
        let (a, b) = (self.int(lhs)?, self.int(rhs)?);
        Some(match op {
            Add => match (&a, &b) {
                (Term::IntConst(0), other) | (other, Term::IntConst(0)) => Int(other.clone()),
                _ => Int(signed_sum(Term::Add(a.into(), b.into()))),
            },
            Sub => match (&a, &b) {
                (_, Term::IntConst(0)) => Int(a),
                _ if a == b => Int(ZERO),
                _ => Int(signed_sum(Term::Sub(a.into(), b.into()))),
            },
            Mul => match (&a, &b) {
                (Term::IntConst(0), _) | (_, Term::IntConst(0)) => Int(ZERO),
                (Term::IntConst(1), other) | (other, Term::IntConst(1)) => Int(other.clone()),
                (Term::IntConst(-1), other) | (other, Term::IntConst(-1)) => {
                    Int(signed_sum(Term::Neg(other.clone().into())))
                }
                _ => Int(word(Term::Mul(a.into(), b.into()))),
            },
            Div => {
                fn safe_div(a: Term, b: Term) -> Term {
                    match b {
                        Term::IntConst(1) => a,
                        Term::IntConst(0) => ZERO,
                        Term::Ite(c, t, e)
                            if !matches!(*t, Term::Ite(..)) && !matches!(*e, Term::Ite(..)) =>
                        {
                            Term::Ite(c, safe_div(a.clone(), *t).into(), safe_div(a, *e).into())
                        }
                        _ => {
                            // Definitions also occur on untaken paths. Give them a total
                            // value there. Execution separately models the zero trap.
                            let zero = Formula::Eq(b.clone(), ZERO);
                            let result = Term::Div(a.into(), b.into());
                            Term::Ite(zero.into(), ZERO.into(), result.into())
                        }
                    }
                }
                Int(safe_div(a, b))
            }
            Mod => {
                fn safe_mod(a: Term, b: Term) -> Term {
                    match b {
                        Term::IntConst(1) | Term::IntConst(0) => ZERO,
                        Term::Ite(c, t, e)
                            if !matches!(*t, Term::Ite(..)) && !matches!(*e, Term::Ite(..)) =>
                        {
                            Term::Ite(c, safe_mod(a.clone(), *t).into(), safe_mod(a, *e).into())
                        }
                        _ => {
                            let zero = Formula::Eq(b.clone(), ZERO);
                            let result = Term::Mod(a.into(), b.into());
                            Term::Ite(zero.into(), ZERO.into(), result.into())
                        }
                    }
                }
                Int(safe_mod(a, b))
            }
            Eq => Bool(Formula::Eq(a, b)),
            Neq => Bool(Formula::Neq(a, b)),
            Lt => Bool(Formula::Lt(a, b)),
            Lte => Bool(Formula::Lte(a, b)),
            Gt => Bool(Formula::Gt(a, b)),
            Gte => Bool(Formula::Gte(a, b)),
            And | Or => return None,
        })
    }

    fn evaluate(&self, inst: &IrInst, vreg_types: &[IrType]) -> Option<Value> {
        use IrInst::*;
        if is_float_inst(vreg_types, inst) {
            return None;
        }
        Some(match *inst {
            ConstInt { value, .. } => Value::Int(Term::IntConst(value.into())),
            ConstBool { value, .. } => {
                Value::Bool(if value { Formula::True } else { Formula::False })
            }
            Copy { src, .. } => self.regs.get(&src)?.clone(),
            Select {
                cond,
                then_val,
                else_val,
                ..
            } => {
                let c = self.boolean(cond)?;
                if let (Some(t), Some(e)) = (self.int(then_val), self.int(else_val)) {
                    if t == e {
                        Value::Int(t)
                    } else {
                        Value::Int(Term::Ite(c.into(), t.into(), e.into()))
                    }
                } else if let (Some(t), Some(e)) = (self.boolean(then_val), self.boolean(else_val))
                {
                    if t == e {
                        Value::Bool(t)
                    } else {
                        Value::Bool(Formula::Or(vec![
                            Formula::And(vec![c.clone(), t]),
                            Formula::And(vec![Formula::Not(c.into()), e]),
                        ]))
                    }
                } else {
                    return None;
                }
            }
            LoadSlot { slot, .. } => self.regs.get(self.slots.get(&slot)?)?.clone(),
            BinOp { op, lhs, rhs, .. } => self.binary(op, lhs, rhs)?,
            UnaryOp {
                op: IrUnaryOp::Not,
                src,
                ..
            } => Value::Bool(Formula::Not(self.boolean(src)?.into())),
            UnaryOp {
                op: IrUnaryOp::Neg,
                src,
                ..
            } => Value::Int(signed_sum(Term::Neg(self.int(src)?.into()))),
            Clamp { val, low, high, .. } => {
                let (low, high) = (self.int(low)?, self.int(high)?);
                let clamp = Term::Clamp {
                    value: self.int(val)?.into(),
                    low: low.clone().into(),
                    high: high.clone().into(),
                };
                // Both backends apply the upper bound last, even for inverted bounds.
                Value::Int(Term::Ite(
                    Formula::Gt(low, high.clone()).into(),
                    high.into(),
                    clamp.into(),
                ))
            }
            PercentRound {
                val,
                rate,
                subtract,
                ..
            } => Value::Int(word(Term::PercentRound {
                value: self.int(val)?.into(),
                rate: self.int(rate)?.into(),
                subtract,
            })),
            ListNew { ref elems, .. } => Value::ListLength(Term::IntConst(elems.len() as i128)),
            ListLen { list, .. } => Value::Int(self.length(list)?),
            _ => return None,
        })
    }

    // Let dvc4 reduce small constant expressions directly before introducing
    // an auxiliary. Copies and slot traffic do not grow the expression.
    fn expression_depth(&self, inst: &IrInst) -> u8 {
        let depth = |r: &VReg| self.depth.get(r).copied().unwrap_or(0);
        match inst {
            IrInst::Copy { src, .. } => depth(src),
            IrInst::LoadSlot { slot, .. } => self.slots.get(slot).map_or(0, depth),
            IrInst::Select {
                cond,
                then_val,
                else_val,
                ..
            } => 1 + depth(cond).max(depth(then_val)).max(depth(else_val)),
            IrInst::UnaryOp { src, .. } => 1 + depth(src),
            IrInst::BinOp { lhs, rhs, .. }
            | IrInst::PercentRound {
                val: lhs,
                rate: rhs,
                ..
            } => 1 + depth(lhs).max(depth(rhs)),
            IrInst::Clamp { val, low, high, .. } => 1 + depth(val).max(depth(low)).max(depth(high)),
            _ => 0,
        }
    }

    // Unknown writes must kill old facts, including facts about aliased lists.
    fn step(&mut self, inst: &IrInst, vreg_types: &[IrType], context: &mut Context) -> Option<()> {
        match *inst {
            IrInst::StoreSlot { slot, val } => {
                self.slots.insert(slot, val);
                self.regs.get(&val)?;
            }
            IrInst::ListAppend { .. }
            | IrInst::Call { .. }
            | IrInst::CallCap { .. }
            | IrInst::CCall { .. }
            | IrInst::CMemWrite { .. }
            | IrInst::HostStdCall { .. } => {
                self.forget_lists();
                return None;
            }
            IrInst::Nop => {}
            _ => {
                let dst = inst.dst()?;
                let value = self.evaluate(inst, vreg_types);
                self.regs.remove(&dst);
                let value = value?;
                let atomic = matches!(
                    value,
                    Value::Int(Term::Var(_) | Term::IntConst(_))
                        | Value::Bool(Formula::BoolVar(_) | Formula::True | Formula::False)
                );
                let depth = if atomic { 0 } else { self.expression_depth(inst) };
                if depth >= 3 {
                    self.regs.insert(dst, context.bind(value));
                    self.depth.insert(dst, 0);
                } else {
                    self.depth.insert(dst, depth);
                    self.regs.insert(dst, value);
                }
            }
        }
        Some(())
    }

    fn check(&self, inst: &IrInst) -> Option<Formula> {
        match *inst {
            IrInst::AssertNonZero { val, .. } => Some(Formula::Neq(self.int(val)?, ZERO)),
            IrInst::AssertInBounds { list, idx, .. } => {
                let index = self.int(idx)?;
                Some(Formula::And(vec![
                    Formula::Gte(index.clone(), ZERO),
                    Formula::Lt(index, self.length(list)?),
                ]))
            }
            _ => None,
        }
    }
}

fn successors(term: &IrTerminator) -> impl Iterator<Item = BlockId> {
    match *term {
        IrTerminator::Jump(id) => [Some(id), None],
        IrTerminator::Branch {
            then_bb, else_bb, ..
        } => [Some(then_bb), Some(else_bb)],
        _ => [None, None],
    }
    .into_iter()
    .flatten()
}

fn block_indices(func: &IrFunction) -> HashMap<BlockId, usize> {
    func.blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect()
}

fn prove_checks(func: &mut IrFunction, solver: SolverMode, report: &mut OptimizationReport) {
    let indices = block_indices(func);
    // Count function entry as an incoming edge, including for a loop at bb0.
    let mut predecessors = HashMap::from([(BlockId(0), 1usize)]);
    for block in &func.blocks {
        for target in successors(&block.term) {
            *predecessors.entry(target).or_insert(0) += 1;
        }
    }
    let inputs = State::inputs(func, func);
    let initial = assumptions(func);
    let mut pending = vec![(BlockId(0), inputs.clone(), initial.clone())];
    let mut seen = HashSet::new();
    while let Some((id, mut state, mut path)) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        if predecessors[&id] > 1 {
            state = inputs.clone();
            state.forget_lists();
            path.clone_from(&initial);
        }
        let Some(&index) = indices.get(&id) else {
            continue;
        };
        let block = &mut func.blocks[index];
        let valid = |path: &Context, goal: &Formula| {
            matches!(
                prove_valid(&path.facts, goal, &func.hints.vars, solver),
                ProofResult::Proved
            )
        };
        for inst in &mut block.insts {
            if let Some(goal) = state.check(inst) {
                if valid(&path, &goal) {
                    report.eliminate(&func.name, id, inst);
                }
            } else {
                state.step(inst, &func.vreg_types, &mut path);
            }
        }
        if let IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        } = block.term
        {
            let mut other_path = path.clone();
            if let Some(condition) = state.boolean(cond) {
                let negative = Formula::Not(condition.clone().into());
                if valid(&path, &condition) {
                    block.term = IrTerminator::Jump(then_bb);
                } else if valid(&path, &negative) {
                    block.term = IrTerminator::Jump(else_bb);
                } else {
                    path.facts.push(condition);
                    other_path.facts.push(negative);
                }
            }
            if matches!(block.term, IrTerminator::Branch { .. }) {
                pending.push((else_bb, state.clone(), other_path));
                pending.push((then_bb, state, path));
                continue;
            }
            report.branches_pruned += 1;
        }
        if let IrTerminator::Jump(target) = block.term {
            pending.push((target, state, path));
        }
    }
}

fn removable(inst: &IrInst) -> bool {
    use IrInst::*;
    match inst {
        // Both backends can trap even if the arithmetic result is unused.
        BinOp {
            op: IrBinOp::Div | IrBinOp::Mod,
            ..
        } => false,
        ConstInt { .. }
        | ConstFloat { .. }
        | ConstBool { .. }
        | ConstStr { .. }
        | Copy { .. }
        | BitcastFloatToInt { .. }
        | BitcastIntToFloat { .. }
        | Select { .. }
        | LoadSlot { .. }
        | BinOp { .. }
        | UnaryOp { .. }
        | Clamp { .. }
        | PercentRound { .. }
        | IntToStr { .. }
        | FloatToStr { .. }
        | BoolToStr { .. }
        | StrConcat { .. }
        | StrContains { .. }
        | AllocRecord { .. }
        | AllocCap { .. }
        | CCallbackPtr { .. }
        | LoadField { .. }
        | ListNew { .. }
        | ListLen { .. }
        | ListGetOrDefault { .. }
        | ListGet { .. }
        | ListTake { .. }
        | ListSum { .. }
        | ListDot { .. }
        | ListWeightedSum { .. }
        | MatMulSum { .. }
        | SimdFloatBatch { .. }
        | CoupledModSum { .. }
        | MapNew { .. }
        | MapGetOrDefault { .. }
        | MapHas { .. }
        | MapLen { .. }
        | ModLinearSum { .. }
        | Nop => true,
        _ => false,
    }
}

fn remove_dead_code(func: &mut IrFunction, report: &mut OptimizationReport) {
    let indices = block_indices(func);
    let mut reachable = HashSet::new();
    let mut pending = vec![BlockId(0)];
    while let Some(id) = pending.pop() {
        if reachable.insert(id)
            && let Some(&i) = indices.get(&id)
        {
            pending.extend(successors(&func.blocks[i].term));
        }
    }
    if let Some(&entry) = indices.get(&BlockId(0)) {
        func.blocks.swap(0, entry);
    }
    func.blocks.retain(|b| reachable.contains(&b.id));
    report.unreachable_blocks_removed += indices.len() - func.blocks.len();

    let mut loaded_slots = HashSet::new();
    for block in &func.blocks {
        for inst in &block.insts {
            if let IrInst::LoadSlot { slot, .. } = *inst {
                loaded_slots.insert(slot);
            }
        }
    }
    let is_removable = |inst: &IrInst| match inst {
        IrInst::StoreSlot { slot, .. } => !loaded_slots.contains(slot),
        _ => removable(inst),
    };

    let mut definitions = HashMap::new();
    let mut needed = Vec::new();
    for (i, block) in func.blocks.iter_mut().enumerate() {
        if let Some(reg) = term_operand(&mut block.term) {
            needed.push(*reg);
        }
        for (j, inst) in block.insts.iter_mut().enumerate() {
            if is_removable(inst) {
                if let Some(dst) = inst.dst() {
                    definitions.insert(dst, (i, j));
                }
            } else {
                operands(inst, |r| needed.push(*r));
            }
        }
    }
    let mut live = HashSet::new();
    while let Some(reg) = needed.pop() {
        if live.insert(reg)
            && let Some(&(i, j)) = definitions.get(&reg)
        {
            operands(&mut func.blocks[i].insts[j], |r| needed.push(*r));
        }
    }
    for block in &mut func.blocks {
        let count = block.insts.len();
        block
            .insts
            .retain(|inst| !is_removable(inst) || inst.dst().is_some_and(|r| live.contains(&r)));
        report.dead_insts_removed += count - block.insts.len();
    }
}

fn compute_dominators(
    func: &IrFunction,
    indices: &HashMap<BlockId, usize>,
    preds: &[Vec<usize>],
) -> Vec<Vec<bool>> {
    let n = func.blocks.len();
    let mut dom = vec![vec![true; n]; n];
    let Some(&entry) = indices.get(&BlockId(0)) else {
        return dom;
    };
    dom[entry] = vec![false; n];
    dom[entry][entry] = true;

    let mut changed = true;
    while changed {
        changed = false;
        for b in 0..n {
            if b == entry || preds[b].is_empty() {
                continue;
            }
            let mut next = vec![true; n];
            for &p in &preds[b] {
                for i in 0..n {
                    next[i] &= dom[p][i];
                }
            }
            next[b] = true;
            if next != dom[b] {
                dom[b] = next;
                changed = true;
            }
        }
    }
    dom
}

fn inst_operands_readonly(inst: &IrInst) -> Vec<VReg> {
    let mut cloned = inst.clone();
    let mut regs = Vec::new();
    operands(&mut cloned, |r| regs.push(*r));
    regs
}

fn is_licm_pure_inst(
    inst: &IrInst,
    loop_written_slots: &HashSet<SlotId>,
    outer_written_slots: &HashSet<SlotId>,
    preheader_unconditional: bool,
) -> bool {
    match *inst {
        IrInst::ConstInt { .. }
        | IrInst::ConstFloat { .. }
        | IrInst::ConstBool { .. }
        | IrInst::ConstStr { .. }
        | IrInst::Copy { .. }
        | IrInst::BitcastFloatToInt { .. }
        | IrInst::BitcastIntToFloat { .. }
        | IrInst::Select { .. }
        | IrInst::UnaryOp { .. }
        | IrInst::Clamp { .. }
        | IrInst::PercentRound { .. } => true,
        IrInst::BinOp { op, .. } => !matches!(op, IrBinOp::Div | IrBinOp::Mod),
        IrInst::LoadSlot { slot, .. } => {
            preheader_unconditional
                && !loop_written_slots.contains(&slot)
                && outer_written_slots.contains(&slot)
        }
        _ => false,
    }
}

/// Hoist loop-invariant pure, non-trapping instructions out of natural loops
/// into each loop's unique preheader block.
fn licm(func: &mut IrFunction, report: &mut OptimizationReport) {
    let n = func.blocks.len();
    if n < 2 {
        return;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return;
    }

    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    // Group backedges (tail -> header where header dominates tail) by header.
    let mut loop_tails: HashMap<usize, Vec<usize>> = HashMap::new();
    for (tail, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&header) = indices.get(&succ)
                && dom[tail][header]
            {
                loop_tails.entry(header).or_default().push(tail);
            }
        }
    }
    if loop_tails.is_empty() {
        return;
    }

    // Collect natural loop bodies and sort innermost first.
    let mut loops: Vec<(usize, Vec<usize>, HashSet<usize>)> = Vec::new();
    for (header, tails) in loop_tails {
        if func.blocks[header].id == BlockId(0) {
            continue;
        }
        let mut body = HashSet::from([header]);
        let mut stack = tails.clone();
        while let Some(u) = stack.pop() {
            if body.insert(u) {
                for &p in &preds[u] {
                    if !body.contains(&p) {
                        stack.push(p);
                    }
                }
            }
        }
        loops.push((header, tails, body));
    }
    loops.sort_by_key(|(_, _, body)| body.len());

    // Track single-definition SSA VRegs and their defining block.
    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_block.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_block.insert(dst, Some(b_idx));
            }
        }
    }

    for (header, tails, body) in loops {
        let outside_preds: Vec<usize> = preds[header]
            .iter()
            .copied()
            .filter(|p| !body.contains(p))
            .collect();
        if outside_preds.len() != 1 {
            continue;
        }
        let preheader = outside_preds[0];
        let header_id = func.blocks[header].id;
        let preheader_unconditional =
            matches!(func.blocks[preheader].term, IrTerminator::Jump(t) if t == header_id);

        // Eligible blocks inside the loop must dominate every backedge tail.
        let mut eligible_blocks: Vec<usize> = body
            .iter()
            .copied()
            .filter(|&b| tails.iter().all(|&t| dom[t][b]))
            .collect();
        // Visit header first, then in block index order for stable hoisting.
        eligible_blocks.sort_by_key(|&b| (b != header, b));

        let mut loop_written_slots = HashSet::new();
        let mut outer_written_slots = HashSet::new();
        for (b_idx, block) in func.blocks.iter().enumerate() {
            for inst in &block.insts {
                if let IrInst::StoreSlot { slot, .. } = *inst {
                    if body.contains(&b_idx) {
                        loop_written_slots.insert(slot);
                    } else {
                        outer_written_slots.insert(slot);
                    }
                }
            }
        }

        let mut loop_defs: HashSet<VReg> = HashSet::new();
        for &b_idx in &body {
            for inst in &func.blocks[b_idx].insts {
                if let Some(dst) = inst.dst() {
                    loop_defs.insert(dst);
                }
            }
        }

        loop {
            let mut hoisted_this_round = Vec::new();
            for &b_idx in &eligible_blocks {
                let mut keep = Vec::with_capacity(func.blocks[b_idx].insts.len());
                for inst in std::mem::take(&mut func.blocks[b_idx].insts) {
                    let can_hoist = is_licm_pure_inst(
                        &inst,
                        &loop_written_slots,
                        &outer_written_slots,
                        preheader_unconditional,
                    ) && inst.dst().is_some_and(|d| def_counts.get(&d) == Some(&1))
                        && inst_operands_readonly(&inst).into_iter().all(|op| {
                            if loop_defs.contains(&op) {
                                return false;
                            }
                            match def_block.get(&op) {
                                Some(None) => true,
                                Some(Some(db)) => dom[preheader][*db],
                                None => false,
                            }
                        });
                    if can_hoist {
                        if let Some(dst) = inst.dst() {
                            loop_defs.remove(&dst);
                            def_block.insert(dst, Some(preheader));
                        }
                        hoisted_this_round.push(inst);
                    } else {
                        keep.push(inst);
                    }
                }
                func.blocks[b_idx].insts = keep;
            }
            if hoisted_this_round.is_empty() {
                break;
            }
            report.hoisted_insts += hoisted_this_round.len();
            func.blocks[preheader].insts.extend(hoisted_this_round);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum GvnKey {
    Bin(IrBinOp, VReg, VReg),
    Unary(IrUnaryOp, VReg),
    Select(VReg, VReg, VReg),
    Clamp(VReg, VReg, VReg),
    PercentRound(VReg, VReg, bool),
    LoadField(VReg, u32),
}

fn gvn_key_for_inst(
    inst: &IrInst,
    single_def: &HashSet<VReg>,
    vreg_types: &[IrType],
) -> Option<GvnKey> {
    let ok = |r: VReg| single_def.contains(&r);
    match *inst {
        IrInst::BinOp { op, lhs, rhs, .. }
            if !matches!(op, IrBinOp::Div | IrBinOp::Mod)
                && !is_float_inst(vreg_types, inst)
                && ok(lhs)
                && ok(rhs) =>
        {
            let (a, b) = if matches!(
                op,
                IrBinOp::Add | IrBinOp::Mul | IrBinOp::Eq | IrBinOp::Neq | IrBinOp::And | IrBinOp::Or
            ) && lhs.0 > rhs.0
            {
                (rhs, lhs)
            } else {
                (lhs, rhs)
            };
            Some(GvnKey::Bin(op, a, b))
        }
        IrInst::UnaryOp { op, src, .. } if !is_float_inst(vreg_types, inst) && ok(src) => {
            Some(GvnKey::Unary(op, src))
        }
        IrInst::Select {
            cond,
            then_val,
            else_val,
            ..
        } if ok(cond) && ok(then_val) && ok(else_val) => {
            Some(GvnKey::Select(cond, then_val, else_val))
        }
        IrInst::Clamp { val, low, high, .. } if ok(val) && ok(low) && ok(high) => {
            Some(GvnKey::Clamp(val, low, high))
        }
        IrInst::PercentRound {
            val,
            rate,
            subtract,
            ..
        } if ok(val) && ok(rate) => Some(GvnKey::PercentRound(val, rate, subtract)),
        IrInst::LoadField { ptr, field_idx, .. } if ok(ptr) => {
            Some(GvnKey::LoadField(ptr, field_idx))
        }
        _ => None,
    }
}

/// Dominator-tree Global Value Numbering / Common Subexpression Elimination for
/// pure, non-trapping SSA expressions and immutable record field loads.
fn gvn_cse(func: &mut IrFunction, report: &mut OptimizationReport) {
    let n = func.blocks.len();
    if n == 0 {
        return;
    }
    let indices = block_indices(func);
    let Some(&entry) = indices.get(&BlockId(0)) else {
        return;
    };

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
    }
    for block in &func.blocks {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
            }
        }
    }
    let single_def: HashSet<VReg> = def_counts
        .into_iter()
        .filter(|(_, c)| *c == 1)
        .map(|(r, _)| r)
        .collect();

    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    // Build immediate dominator tree children.
    let mut dom_children: Vec<Vec<usize>> = vec![Vec::new(); n];
    for b in 0..n {
        if b == entry || !dom[b][entry] {
            continue;
        }
        // Strict dominators of b: every d != b with dom[b][d] == true.
        // The immediate dominator is the strict dominator dominated by all other strict dominators.
        let strict: Vec<usize> = (0..n).filter(|&d| d != b && dom[b][d]).collect();
        if let Some(&idom) = strict
            .iter()
            .find(|&&cand| strict.iter().all(|&other| dom[cand][other]))
        {
            dom_children[idom].push(b);
        }
    }

    fn walk_dom(
        b: usize,
        func: &mut IrFunction,
        dom_children: &[Vec<usize>],
        single_def: &HashSet<VReg>,
        table: &mut HashMap<GvnKey, VReg>,
        report: &mut OptimizationReport,
    ) {
        let mut inserted = Vec::new();
        let vreg_types = func.vreg_types.clone();
        for inst in &mut func.blocks[b].insts {
            if let Some(dst) = inst.dst()
                && single_def.contains(&dst)
                && let Some(key) = gvn_key_for_inst(inst, single_def, &vreg_types)
            {
                if let Some(&existing) = table.get(&key) {
                    *inst = IrInst::Copy { dst, src: existing };
                    report.gvn_eliminated += 1;
                } else {
                    table.insert(key.clone(), dst);
                    inserted.push(key);
                }
            }
        }
        for &child in &dom_children[b] {
            walk_dom(child, func, dom_children, single_def, table, report);
        }
        for key in inserted {
            table.remove(&key);
        }
    }

    let mut table = HashMap::new();
    walk_dom(entry, func, &dom_children, &single_def, &mut table, report);
}

/// Intra-block Dead Store Elimination: removes overwritten slot stores and no-op
/// reload-then-store sequences within a basic block.
fn eliminate_dead_stores(func: &mut IrFunction, report: &mut OptimizationReport) {
    for block in &mut func.blocks {
        // Backward pass: a StoreSlot to `s` followed by another StoreSlot to `s`
        // without any intervening LoadSlot(s) is dead.
        let mut overwritten: HashSet<SlotId> = HashSet::new();
        for inst in block.insts.iter_mut().rev() {
            match *inst {
                IrInst::StoreSlot { slot, .. } => {
                    if overwritten.contains(&slot) {
                        *inst = IrInst::Nop;
                        report.dead_stores_eliminated += 1;
                    } else {
                        overwritten.insert(slot);
                    }
                }
                IrInst::LoadSlot { slot, .. } => {
                    overwritten.remove(&slot);
                }
                _ => {}
            }
        }
        // Forward pass: StoreSlot(s, v) where v was loaded from s with no intervening
        // store to s is a no-op.
        let mut loaded_from: HashMap<VReg, SlotId> = HashMap::new();
        let mut dirty_slots: HashSet<SlotId> = HashSet::new();
        for inst in &mut block.insts {
            match *inst {
                IrInst::LoadSlot { dst, slot } => {
                    loaded_from.insert(dst, slot);
                    dirty_slots.remove(&slot);
                }
                IrInst::StoreSlot { slot, val } => {
                    if loaded_from.get(&val) == Some(&slot) && !dirty_slots.contains(&slot) {
                        *inst = IrInst::Nop;
                        report.dead_stores_eliminated += 1;
                    } else {
                        dirty_slots.insert(slot);
                    }
                }
                _ => {}
            }
        }
    }
}

/// Convert pure, trap-free, call-free, alloc-free diamonds and triangles into
/// straight-line branchless `IrInst::Select` sequences.
fn if_convert_diamonds(func: &mut IrFunction, report: &mut OptimizationReport) {
    let mut converted = false;
    for _ in 0..32 {
        if !if_convert_one_diamond(func, report) {
            break;
        }
        converted = true;
        remove_dead_code(func, report);
        merge_linear_blocks(func);
    }
    if converted {
        // Eliminate intra-block dead StoreSlots overwritten before any LoadSlot of the same slot.
        for block in &mut func.blocks {
            let mut overwritten: HashSet<SlotId> = HashSet::new();
            for inst in block.insts.iter_mut().rev() {
                match *inst {
                    IrInst::StoreSlot { slot, .. } => {
                        if overwritten.contains(&slot) {
                            *inst = IrInst::Nop;
                        } else {
                            overwritten.insert(slot);
                        }
                    }
                    IrInst::LoadSlot { slot, .. } => {
                        overwritten.remove(&slot);
                    }
                    _ => {}
                }
            }
            block.insts.retain(|i| !matches!(i, IrInst::Nop));
        }
    }
}

fn if_convert_one_diamond(func: &mut IrFunction, report: &mut OptimizationReport) -> bool {
    let n = func.blocks.len();
    if n < 3 {
        return false;
    }
    let indices = block_indices(func);
    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
    }
    for block in &func.blocks {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
            }
            if let IrInst::ConstInt { dst, value } = *inst {
                const_ints.insert(dst, value);
            }
        }
    }
    const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
    loop {
        let mut added = false;
        for block in &func.blocks {
            for inst in &block.insts {
                if let IrInst::Copy { dst, src } = *inst
                    && def_counts.get(&dst) == Some(&1)
                    && !const_ints.contains_key(&dst)
                    && let Some(&val) = const_ints.get(&src)
                {
                    const_ints.insert(dst, val);
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
    }

    let check_arm = |arm_idx: usize, vreg_types: &[IrType]| -> Option<BTreeSet<SlotId>> {
        let block = &func.blocks[arm_idx];
        let mut non_nop = 0usize;
        let mut written = BTreeSet::new();
        let mut arm_defs = HashSet::new();
        let mut local_consts = const_ints.clone();
        for inst in &block.insts {
            if matches!(inst, IrInst::Nop) {
                continue;
            }
            non_nop += 1;
            if non_nop > 16 {
                return None;
            }
            if let Some(dst) = inst.dst() {
                if def_counts.get(&dst) != Some(&1) {
                    return None;
                }
                arm_defs.insert(dst);
            }
            match *inst {
                IrInst::ConstInt { dst, value } => {
                    local_consts.insert(dst, value);
                }
                IrInst::Copy { dst, src } => {
                    if let Some(&v) = local_consts.get(&src) {
                        local_consts.insert(dst, v);
                    }
                }
                IrInst::ConstFloat { .. }
                | IrInst::ConstBool { .. }
                | IrInst::ConstStr { .. }
                | IrInst::Select { .. }
                | IrInst::LoadSlot { .. }
                | IrInst::UnaryOp { .. }
                | IrInst::Clamp { .. }
                | IrInst::PercentRound { .. } => {}
                IrInst::StoreSlot { slot, .. } => {
                    written.insert(slot);
                }
                IrInst::BinOp { op, lhs, rhs, .. } => {
                    if matches!(op, IrBinOp::Div | IrBinOp::Mod) {
                        if is_float_vreg(vreg_types, lhs) || is_float_vreg(vreg_types, rhs) {
                            if op != IrBinOp::Div {
                                return None;
                            }
                        } else {
                            let c = local_consts.get(&rhs).copied()?;
                            // Only allow power-of-two integer div/mod (`c >= 2` and power of two)
                            // inside speculative if-converted arms; non-power-of-two div/mod costs
                            // an expensive multiply-high sequence or hardware divide on every trip.
                            if !(c >= 2 && (c as u64).is_power_of_two()) {
                                return None;
                            }
                        }
                    }
                }
                _ => return None,
            }
        }

        // Verify no VReg defined inside this arm is used outside this block.
        if !arm_defs.is_empty() {
            for (bi, blk) in func.blocks.iter().enumerate() {
                if bi == arm_idx {
                    continue;
                }
                if blk
                    .insts
                    .iter()
                    .any(|i| inst_operands_readonly(i).iter().any(|r| arm_defs.contains(r)))
                {
                    return None;
                }
                if match blk.term {
                    IrTerminator::Branch { cond, .. } => arm_defs.contains(&cond),
                    IrTerminator::Return(Some(r)) => arm_defs.contains(&r),
                    _ => false,
                } {
                    return None;
                }
            }
        }
        Some(written)
    };

    struct IfConvPlan {
        pred_idx: usize,
        cond: VReg,
        then_idx: Option<usize>,
        else_idx: Option<usize>,
        merge_bb: BlockId,
        then_written: BTreeSet<SlotId>,
        else_written: BTreeSet<SlotId>,
    }

    let mut chosen: Option<IfConvPlan> = None;

    for pred_idx in 0..n {
        let pred_id = func.blocks[pred_idx].id;
        let IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        } = func.blocks[pred_idx].term
        else {
            continue;
        };
        if then_bb == else_bb {
            continue;
        }
        let (Some(&t_idx), Some(&e_idx)) = (indices.get(&then_bb), indices.get(&else_bb)) else {
            continue;
        };
        let is_single_pred_arm = |arm_idx: usize| -> bool {
            arm_idx != pred_idx
                && func.blocks[arm_idx].id != BlockId(0)
                && preds[arm_idx].len() == 1
                && preds[arm_idx][0] == pred_idx
        };

        let candidate = match (
            is_single_pred_arm(t_idx),
            &func.blocks[t_idx].term,
            is_single_pred_arm(e_idx),
            &func.blocks[e_idx].term,
        ) {
            (true, &IrTerminator::Jump(tm), true, &IrTerminator::Jump(em))
                if tm == em && tm != pred_id && tm != then_bb && tm != else_bb =>
            {
                Some((Some(t_idx), Some(e_idx), tm))
            }
            (true, &IrTerminator::Jump(tm), _, _) if tm == else_bb && else_bb != pred_id => {
                Some((Some(t_idx), None, else_bb))
            }
            (_, _, true, &IrTerminator::Jump(em)) if em == then_bb && then_bb != pred_id => {
                Some((None, Some(e_idx), then_bb))
            }
            _ => None,
        };

        let Some((then_idx, else_idx, merge_bb)) = candidate else {
            continue;
        };

        let then_written = if let Some(ti) = then_idx {
            let Some(w) = check_arm(ti, &func.vreg_types) else {
                continue;
            };
            w
        } else {
            BTreeSet::new()
        };
        let else_written = if let Some(ei) = else_idx {
            let Some(w) = check_arm(ei, &func.vreg_types) else {
                continue;
            };
            w
        } else {
            BTreeSet::new()
        };

        let mut all_written = then_written.clone();
        all_written.extend(&else_written);
        if all_written.len() > 4 {
            continue;
        }

        // Multi-op floating-point diamond heuristic (analogous to GCC -O3 if-conversion):
        // When both arms perform multi-cycle floating-point arithmetic (>= 2 FP ops each,
        // e.g. `(x + a) * b` vs `(x - c) * d`), speculative if-conversion doubles FP port
        // pressure and inserts `vblendvpd`/`fcsel` directly into the loop-carried FP
        // dependency chain (+1 cycle on Zen 4, +3 cycles on Apple M4). Keep lightweight
        // float selects (min/max/clamp/single-op) branchless, and keep heavy dual-arm FP
        // arithmetic branched so the CPU's branch predictor breaks the dependency chain.
        if let (Some(ti), Some(ei)) = (then_idx, else_idx) {
            let count_fp_arith = |idx: usize| -> usize {
                func.blocks[idx]
                    .insts
                    .iter()
                    .filter(|inst| {
                        matches!(
                            inst,
                            IrInst::BinOp {
                                op: IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul | IrBinOp::Div,
                                ..
                            } if is_float_inst(&func.vreg_types, inst)
                        )
                    })
                    .count()
            };
            if count_fp_arith(ti) >= 2 && count_fp_arith(ei) >= 2 {
                continue;
            }
        }

        // Critical-path recurrence heuristic (analogous to LLVM EarlyIfConversion):
        // Do not chain a one-sided rare threshold guard (`if x > LARGE_CONST { ... }`)
        // onto a slot already updated by a `Select` in the same block, because chaining
        // a second `CMOV`/`CSEL` adds +2 cycles directly to the loop-carried recurrence
        // critical path while a predicted cold guard costs 0 cycles when not taken.
        if then_written.is_empty() || else_written.is_empty() {
            let mut select_written_slots: HashSet<SlotId> = HashSet::new();
            let mut select_defs: HashSet<VReg> = HashSet::new();
            let mut large_threshold_cmp = false;
            for inst in &func.blocks[pred_idx].insts {
                match *inst {
                    IrInst::Select { dst, .. } => {
                        select_defs.insert(dst);
                    }
                    IrInst::StoreSlot { slot, val } if select_defs.contains(&val) => {
                        select_written_slots.insert(slot);
                    }
                    IrInst::BinOp {
                        dst, op, lhs, rhs, ..
                    } if dst == cond
                        && matches!(op, IrBinOp::Gt | IrBinOp::Gte | IrBinOp::Lt | IrBinOp::Lte) =>
                    {
                        let rhs_big = const_ints
                            .get(&rhs)
                            .is_some_and(|&c| c.unsigned_abs() >= 1024);
                        let lhs_big = const_ints
                            .get(&lhs)
                            .is_some_and(|&c| c.unsigned_abs() >= 1024);
                        if rhs_big || lhs_big {
                            large_threshold_cmp = true;
                        }
                    }
                    _ => {}
                }
            }
            if large_threshold_cmp
                && all_written.iter().any(|s| select_written_slots.contains(s))
            {
                continue;
            }
        }

        chosen = Some(IfConvPlan {
            pred_idx,
            cond,
            then_idx,
            else_idx,
            merge_bb,
            then_written,
            else_written,
        });
        break;
    }

    let Some(plan) = chosen else {
        return false;
    };

    let mut all_written: BTreeSet<SlotId> = plan.then_written.clone();
    all_written.extend(&plan.else_written);

    let then_insts = plan
        .then_idx
        .map(|i| func.blocks[i].insts.clone())
        .unwrap_or_default();
    let else_insts = plan
        .else_idx
        .map(|i| func.blocks[i].insts.clone())
        .unwrap_or_default();

    // Determine slots needing pre-branch snapshots: any written slot read before
    // being written in either arm, or written in only one arm.
    let mut snapshot_slots: BTreeSet<SlotId> = BTreeSet::new();
    for &s in &all_written {
        if !plan.then_written.contains(&s) || !plan.else_written.contains(&s) {
            snapshot_slots.insert(s);
        }
    }
    for arm_insts in [&then_insts, &else_insts] {
        let mut written_here: HashSet<SlotId> = HashSet::new();
        for inst in arm_insts {
            match *inst {
                IrInst::LoadSlot { slot, .. } => {
                    if all_written.contains(&slot) && !written_here.contains(&slot) {
                        snapshot_slots.insert(slot);
                    }
                }
                IrInst::StoreSlot { slot, .. } => {
                    written_here.insert(slot);
                }
                _ => {}
            }
        }
    }

    let fresh_vreg = |ty: IrType, func: &mut IrFunction| -> VReg {
        let r = VReg(func.vreg_types.len() as u32);
        func.vreg_types.push(ty);
        r
    };

    let mut pre_map: HashMap<SlotId, VReg> = HashMap::new();
    let mut emitted: Vec<IrInst> = Vec::new();
    for &slot in &snapshot_slots {
        let ty = func
            .slots
            .get(slot.0 as usize)
            .map(|(_, t)| *t)
            .unwrap_or(IrType::Int);
        let pre_v = fresh_vreg(ty, func);
        emitted.push(IrInst::LoadSlot { dst: pre_v, slot });
        pre_map.insert(slot, pre_v);
    }

    let lower_arm = |arm_insts: &[IrInst],
                     base_map: &HashMap<SlotId, VReg>,
                     out: &mut Vec<IrInst>|
     -> HashMap<SlotId, VReg> {
        let mut state = base_map.clone();
        for inst in arm_insts {
            match *inst {
                IrInst::Nop => {}
                IrInst::LoadSlot { dst, slot } => {
                    if let Some(&v) = state.get(&slot) {
                        out.push(IrInst::Copy { dst, src: v });
                    } else {
                        out.push(IrInst::LoadSlot { dst, slot });
                    }
                }
                IrInst::StoreSlot { slot, val } => {
                    state.insert(slot, val);
                }
                _ => out.push(inst.clone()),
            }
        }
        state
    };

    let then_state = lower_arm(&then_insts, &pre_map, &mut emitted);
    let else_state = lower_arm(&else_insts, &pre_map, &mut emitted);

    for &slot in &all_written {
        let tv = then_state[&slot];
        let ev = else_state[&slot];
        if tv == ev {
            emitted.push(IrInst::StoreSlot { slot, val: tv });
        } else {
            let ty = func
                .slots
                .get(slot.0 as usize)
                .map(|(_, t)| *t)
                .unwrap_or(IrType::Int);
            let sel_dst = fresh_vreg(ty, func);
            emitted.push(IrInst::Select {
                dst: sel_dst,
                cond: plan.cond,
                then_val: tv,
                else_val: ev,
            });
            emitted.push(IrInst::StoreSlot { slot, val: sel_dst });
        }
    }

    func.blocks[plan.pred_idx].insts.extend(emitted);
    func.blocks[plan.pred_idx].term = IrTerminator::Jump(plan.merge_bb);
    report.diamonds_if_converted += 1;
    true
}

/// Wrapping-exact 64-bit constant addition reassociation:
/// `(x + c1) + c2 -> x + (c1.wrapping_add(c2))` so unrolled counter increments
/// collapse into independent single-add chains (`i+1, i+2, i+3, i+4`).
fn reassociate_const_adds(func: &mut IrFunction) {
    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut global_consts: HashMap<VReg, i64> = HashMap::new();
    for block in &func.blocks {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
            }
            if let IrInst::ConstInt { dst, value } = *inst {
                global_consts.insert(dst, value);
            }
        }
    }
    global_consts.retain(|r, _| def_counts.get(r) == Some(&1));

    let mut consts: HashMap<VReg, i64> = HashMap::new();
    let mut add_defs: HashMap<VReg, (VReg, i64)> = HashMap::new();
    for block in &mut func.blocks {
        consts.clear();
        consts.extend(global_consts.iter().map(|(&k, &v)| (k, v)));
        add_defs.clear();
        let mut extra_consts: Vec<(usize, IrInst)> = Vec::new();
        for (idx, inst) in block.insts.iter_mut().enumerate() {
            match *inst {
                IrInst::ConstInt { dst, value } => {
                    consts.insert(dst, value);
                }
                IrInst::BinOp {
                    dst,
                    op: IrBinOp::Add,
                    lhs,
                    rhs,
                } => {
                    if is_float_vreg(&func.vreg_types, dst)
                        || is_float_vreg(&func.vreg_types, lhs)
                        || is_float_vreg(&func.vreg_types, rhs)
                    {
                        continue;
                    }
                    let (base, c2) = if let Some(&c) = consts.get(&rhs) {
                        (lhs, c)
                    } else if let Some(&c) = consts.get(&lhs) {
                        (rhs, c)
                    } else {
                        continue;
                    };
                    if let Some(&(orig_base, c1)) = add_defs.get(&base) {
                        let sum = c1.wrapping_add(c2);
                        let new_c = VReg(func.vreg_types.len() as u32);
                        func.vreg_types.push(IrType::Int);
                        consts.insert(new_c, sum);
                        extra_consts.push((
                            idx,
                            IrInst::ConstInt {
                                dst: new_c,
                                value: sum,
                            },
                        ));
                        *inst = IrInst::BinOp {
                            dst,
                            op: IrBinOp::Add,
                            lhs: orig_base,
                            rhs: new_c,
                        };
                        add_defs.insert(dst, (orig_base, sum));
                    } else {
                        add_defs.insert(dst, (base, c2));
                    }
                }
                _ => {}
            }
        }
        if !extra_consts.is_empty() {
            let mut new_insts = Vec::with_capacity(block.insts.len() + extra_consts.len());
            let mut extra_iter = extra_consts.into_iter().peekable();
            for (idx, inst) in block.insts.drain(..).enumerate() {
                while let Some(&(eidx, _)) = extra_iter.peek()
                    && eidx == idx
                {
                    let (_, cinst) = extra_iter.next().unwrap();
                    new_insts.push(cinst);
                }
                new_insts.push(inst);
            }
            block.insts = new_insts;
        }
    }
}

/// Recognize counted loops summing all elements of a list (`idx` from 0 to
/// `ListLen(list)`, accumulating `acc = acc + ListGetOrDefault(list, idx, _)`
/// for `IrType::Int` or `IrType::Float` without mutating or escaping `list`)
/// and replace them with `IrInst::ListSum`.
fn recognize_list_sum_simd(func: &mut IrFunction, report: &mut OptimizationReport) {
    for _ in 0..8 {
        if !recognize_one_list_sum_simd(func, report) {
            break;
        }
        remove_dead_code(func, report);
    }
}

fn recognize_one_list_sum_simd(func: &mut IrFunction, report: &mut OptimizationReport) -> bool {
    let n = func.blocks.len();
    if n < 3 {
        return false;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return false;
    }

    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    let mut const_floats: HashMap<VReg, u64> = HashMap::new();
    let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_block.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_block.insert(dst, Some(b_idx));
            }
            match *inst {
                IrInst::ConstInt { dst, value } => {
                    const_ints.insert(dst, value);
                }
                IrInst::ConstFloat { dst, bits } => {
                    const_floats.insert(dst, bits);
                }
                IrInst::Copy { dst, src } => {
                    copy_src.insert(dst, src);
                }
                _ => {}
            }
        }
    }
    const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
    const_floats.retain(|r, _| def_counts.get(r) == Some(&1));
    copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
    let resolve_copy = |mut r: VReg| -> VReg {
        let mut steps = 0;
        while let Some(&src) = copy_src.get(&r) {
            if src == r || steps >= 32 {
                break;
            }
            r = src;
            steps += 1;
        }
        r
    };
    loop {
        let mut added = false;
        for block in &func.blocks {
            for inst in &block.insts {
                if let IrInst::Copy { dst, src } = *inst
                    && def_counts.get(&dst) == Some(&1)
                {
                    if !const_ints.contains_key(&dst)
                        && let Some(&val) = const_ints.get(&src)
                    {
                        const_ints.insert(dst, val);
                        added = true;
                    }
                    if !const_floats.contains_key(&dst)
                        && let Some(&bits) = const_floats.get(&src)
                    {
                        const_floats.insert(dst, bits);
                        added = true;
                    }
                }
            }
        }
        if !added {
            break;
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum ListSumTag {
        Idx,
        IdxPlusOne,
        ConstOne,
        List,
        Elem,
        Acc(SlotId),
        AccPlusElem(SlotId),
        Other,
    }

    struct ListSumPlan {
        preheader_idx: usize,
        exit_bb: BlockId,
        idx_slot: SlotId,
        acc_slot: SlotId,
        list_slot: Option<SlotId>,
        list_pre_vreg: Option<VReg>,
        is_float: bool,
    }

    let mut chosen: Option<ListSumPlan> = None;

    'search: for header_idx in 0..n {
        let header = &func.blocks[header_idx];
        if header.id == BlockId(0) {
            continue;
        }
        let IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        } = header.term
        else {
            continue;
        };
        let Some(&body_idx) = indices.get(&then_bb) else {
            continue;
        };
        if body_idx == header_idx
            || preds[body_idx].len() != 1
            || preds[body_idx][0] != header_idx
            || func.blocks[body_idx].term != IrTerminator::Jump(header.id)
        {
            continue;
        }
        if preds[header_idx].len() != 2 {
            continue;
        }
        let preheader_idx = if preds[header_idx][0] == body_idx {
            preds[header_idx][1]
        } else if preds[header_idx][1] == body_idx {
            preds[header_idx][0]
        } else {
            continue;
        };
        if func.blocks[preheader_idx].term != IrTerminator::Jump(header.id) {
            continue;
        }
        if !dom[preheader_idx][indices[&BlockId(0)]] || !dom[body_idx][header_idx] {
            continue;
        }

        // Parse header: only LoadSlot, Copy, ListLen, BinOp(Lt), Nop allowed.
        let mut h_loads: HashMap<VReg, SlotId> = HashMap::new();
        let mut h_copies: HashMap<VReg, VReg> = HashMap::new();
        let mut h_lens: HashMap<VReg, VReg> = HashMap::new();
        let mut cond_cmp: Option<(VReg, VReg)> = None;
        for inst in &header.insts {
            match *inst {
                IrInst::Nop => {}
                IrInst::LoadSlot { dst, slot } => {
                    h_loads.insert(dst, slot);
                }
                IrInst::Copy { dst, src } => {
                    h_copies.insert(dst, src);
                }
                IrInst::ListLen { dst, list } => {
                    h_lens.insert(dst, list);
                }
                IrInst::BinOp {
                    dst,
                    op: IrBinOp::Lt,
                    lhs,
                    rhs,
                } if dst == cond && !is_float_inst(&func.vreg_types, inst) => {
                    cond_cmp = Some((lhs, rhs));
                }
                _ => continue 'search,
            }
        }
        let Some((lhs_raw, rhs_raw)) = cond_cmp else {
            continue;
        };
        let resolve_h = |mut r: VReg| -> VReg {
            let mut steps = 0;
            while steps < 32 {
                if let Some(&src) = h_copies.get(&r) {
                    r = src;
                } else if let Some(&src) = copy_src.get(&r) {
                    r = src;
                } else {
                    break;
                }
                steps += 1;
            }
            r
        };
        let cur_i = resolve_h(lhs_raw);
        let len_v = resolve_h(rhs_raw);
        let Some(&idx_slot) = h_loads.get(&cur_i) else {
            continue;
        };
        if func.slots.get(idx_slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
            continue;
        }

        // Resolve `len_v` to `ListLen(list)` in header or preheader (with no intervening list mutation).
        let (list_vreg_in_header, list_slot, list_pre_vreg) = if let Some(&raw_list) =
            h_lens.get(&len_v)
        {
            let lv = resolve_h(raw_list);
            if let Some(&ls) = h_loads.get(&lv) {
                (lv, Some(ls), None)
            } else {
                let dom_ok = def_counts.get(&lv) == Some(&1)
                    && match def_block.get(&lv) {
                        Some(None) => true,
                        Some(Some(db)) => dom[preheader_idx][*db],
                        None => false,
                    };
                if !dom_ok {
                    continue;
                }
                (lv, None, Some(lv))
            }
        } else {
            // Check if `len_v` was computed by `ListLen(list)` in `preheader` with no later mutation.
            let mut found_pre_list: Option<VReg> = None;
            let mut mutated_after = false;
            for inst in &func.blocks[preheader_idx].insts {
                if let IrInst::ListLen { dst, list } = *inst
                    && dst == len_v
                {
                    found_pre_list = Some(list);
                    mutated_after = false;
                } else if found_pre_list.is_some()
                    && matches!(
                        inst,
                        IrInst::ListAppend { .. }
                            | IrInst::Call { .. }
                            | IrInst::CallCap { .. }
                            | IrInst::CCall { .. }
                            | IrInst::CMemWrite { .. }
                            | IrInst::HostStdCall { .. }
                    )
                {
                    mutated_after = true;
                }
            }
            let Some(pl) = found_pre_list else {
                continue;
            };
            if mutated_after {
                continue;
            }
            (pl, None, Some(pl))
        };

        // Verify `idx_slot` is initialized to constant `0` in `preheader`.
        let mut init_zero_ok = false;
        for inst in func.blocks[preheader_idx].insts.iter().rev() {
            if let IrInst::StoreSlot { slot, val } = *inst
                && slot == idx_slot
            {
                init_zero_ok = const_ints.get(&val) == Some(&0);
                break;
            }
        }
        if !init_zero_ok {
            continue;
        }

        // Verify no VReg defined in header or body escapes outside {header, body}.
        let mut loop_defs: HashSet<VReg> = HashSet::new();
        for inst in &header.insts {
            if let Some(d) = inst.dst() {
                loop_defs.insert(d);
            }
        }
        for inst in &func.blocks[body_idx].insts {
            if let Some(d) = inst.dst() {
                loop_defs.insert(d);
            }
        }
        let escapes = func.blocks.iter().enumerate().any(|(bi, blk)| {
            if bi == header_idx || bi == body_idx {
                return false;
            }
            blk.insts
                .iter()
                .any(|inst| inst_operands_readonly(inst).iter().any(|r| loop_defs.contains(r)))
                || match blk.term {
                    IrTerminator::Branch { cond, .. } => loop_defs.contains(&cond),
                    IrTerminator::Return(Some(r)) => loop_defs.contains(&r),
                    _ => false,
                }
        });
        if escapes {
            continue;
        }

        // Symbolically analyze `body`.
        let body = &func.blocks[body_idx];
        if body.insts.is_empty() || body.insts.len() > 32 {
            continue;
        }
        let mut vtags: HashMap<VReg, ListSumTag> = HashMap::new();
        vtags.insert(cur_i, ListSumTag::Idx);
        vtags.insert(resolve_copy(list_vreg_in_header), ListSumTag::List);
        if let Some(lp) = list_pre_vreg {
            vtags.insert(resolve_copy(lp), ListSumTag::List);
        }
        let mut stags: HashMap<SlotId, ListSumTag> = HashMap::new();
        stags.insert(idx_slot, ListSumTag::Idx);
        if let Some(ls) = list_slot {
            stags.insert(ls, ListSumTag::List);
        }

        let mut get_elem_ty: Option<IrType> = None;
        let mut get_count = 0usize;
        let mut idx_updates = 0usize;
        let mut acc_slot_opt: Option<SlotId> = None;
        let mut acc_updates = 0usize;
        let mut temp_written_slots: HashSet<SlotId> = HashSet::new();

        for inst in &body.insts {
            let tag_of = |r: VReg, vt: &HashMap<VReg, ListSumTag>| -> ListSumTag {
                if let Some(&t) = vt.get(&r) {
                    return t;
                }
                let rc = resolve_copy(r);
                if let Some(&t) = vt.get(&rc) {
                    return t;
                }
                if const_ints.get(&r) == Some(&1) || const_ints.get(&rc) == Some(&1) {
                    return ListSumTag::ConstOne;
                }
                ListSumTag::Other
            };
            match *inst {
                IrInst::Nop | IrInst::ConstFloat { .. } => {}
                IrInst::ConstInt { dst, value } => {
                    if value == 1 {
                        vtags.insert(dst, ListSumTag::ConstOne);
                    } else {
                        vtags.insert(dst, ListSumTag::Other);
                    }
                }
                IrInst::Copy { dst, src } => {
                    let t = tag_of(src, &vtags);
                    vtags.insert(dst, t);
                }
                IrInst::LoadSlot { dst, slot } => {
                    let t = stags.get(&slot).copied().unwrap_or(ListSumTag::Acc(slot));
                    vtags.insert(dst, t);
                }
                IrInst::AssertInBounds { list, idx, .. } => {
                    if tag_of(list, &vtags) != ListSumTag::List
                        || tag_of(idx, &vtags) != ListSumTag::Idx
                    {
                        continue 'search;
                    }
                }
                IrInst::ListGetOrDefault {
                    dst, list, idx, ..
                }
                | IrInst::ListGet { dst, list, idx } => {
                    if tag_of(list, &vtags) != ListSumTag::List
                        || tag_of(idx, &vtags) != ListSumTag::Idx
                    {
                        continue 'search;
                    }
                    get_count += 1;
                    get_elem_ty = func.vreg_types.get(dst.0 as usize).copied();
                    vtags.insert(dst, ListSumTag::Elem);
                }
                IrInst::BinOp {
                    dst,
                    op: IrBinOp::Add,
                    lhs,
                    rhs,
                } => {
                    let lt = tag_of(lhs, &vtags);
                    let rt = tag_of(rhs, &vtags);
                    let out = match (lt, rt) {
                        (ListSumTag::Idx, ListSumTag::ConstOne)
                        | (ListSumTag::ConstOne, ListSumTag::Idx) => ListSumTag::IdxPlusOne,
                        (ListSumTag::Acc(s), ListSumTag::Elem)
                        | (ListSumTag::Elem, ListSumTag::Acc(s)) => ListSumTag::AccPlusElem(s),
                        _ => continue 'search,
                    };
                    vtags.insert(dst, out);
                }
                IrInst::StoreSlot { slot, val } => {
                    if Some(slot) == list_slot {
                        continue 'search;
                    }
                    let vt = tag_of(val, &vtags);
                    if slot == idx_slot {
                        if vt != ListSumTag::IdxPlusOne {
                            continue 'search;
                        }
                        idx_updates += 1;
                        stags.insert(slot, ListSumTag::IdxPlusOne);
                    } else if let ListSumTag::AccPlusElem(src_slot) = vt {
                        if src_slot != slot {
                            continue 'search;
                        }
                        if let Some(existing) = acc_slot_opt
                            && existing != slot
                        {
                            continue 'search;
                        }
                        acc_slot_opt = Some(slot);
                        acc_updates += 1;
                        stags.insert(slot, vt);
                    } else {
                        // Allow dead loop-local temporary slots (e.g. `elem_slot`) if never loaded outside `body`.
                        temp_written_slots.insert(slot);
                        stags.insert(slot, vt);
                    }
                }
                _ => continue 'search,
            }
        }

        if get_count != 1 || idx_updates != 1 || acc_updates != 1 {
            continue;
        }
        let Some(acc_slot) = acc_slot_opt else {
            continue;
        };
        if temp_written_slots.contains(&acc_slot) {
            continue;
        }
        let temp_loaded_outside = func.blocks.iter().enumerate().any(|(bi, blk)| {
            if bi == body_idx {
                return false;
            }
            blk.insts.iter().any(|inst| {
                matches!(inst, IrInst::LoadSlot { slot, .. } if temp_written_slots.contains(slot))
            })
        });
        if temp_loaded_outside {
            continue;
        }

        let Some(acc_ty) = func.slots.get(acc_slot.0 as usize).map(|(_, t)| *t) else {
            continue;
        };
        if !matches!(acc_ty, IrType::Int | IrType::Float) || get_elem_ty != Some(acc_ty) {
            continue;
        }
        // IEEE-754 float addition is non-associative: rewriting `acc += xs[i]` into
        // `ListSum(xs)` is only bit-exact when `acc` starts at `+0.0` (bits == 0).
        if acc_ty == IrType::Float {
            let mut init_pos_zero = false;
            for inst in func.blocks[preheader_idx].insts.iter().rev() {
                if let IrInst::StoreSlot { slot, val } = *inst
                    && slot == acc_slot
                {
                    init_pos_zero = const_floats.get(&val) == Some(&0u64);
                    break;
                }
            }
            if !init_pos_zero {
                continue;
            }
        }

        chosen = Some(ListSumPlan {
            preheader_idx,
            exit_bb: else_bb,
            idx_slot,
            acc_slot,
            list_slot,
            list_pre_vreg,
            is_float: acc_ty == IrType::Float,
        });
        break;
    }

    let Some(plan) = chosen else {
        return false;
    };

    let fresh_vreg = |ty: IrType, func: &mut IrFunction| -> VReg {
        let r = VReg(func.vreg_types.len() as u32);
        func.vreg_types.push(ty);
        r
    };

    let acc_ty = if plan.is_float {
        IrType::Float
    } else {
        IrType::Int
    };
    let list_pre = if let Some(lv) = plan.list_pre_vreg {
        lv
    } else {
        let lv = fresh_vreg(IrType::Ptr, func);
        func.blocks[plan.preheader_idx].insts.push(IrInst::LoadSlot {
            dst: lv,
            slot: plan.list_slot.unwrap(),
        });
        lv
    };
    let sum_dst = fresh_vreg(acc_ty, func);
    let len_final = fresh_vreg(IrType::Int, func);

    if plan.is_float {
        let pre = &mut func.blocks[plan.preheader_idx];
        pre.insts.push(IrInst::ListSum {
            dst: sum_dst,
            list: list_pre,
            is_float: true,
            associative: false,
        });
        pre.insts.push(IrInst::StoreSlot {
            slot: plan.acc_slot,
            val: sum_dst,
        });
        pre.insts.push(IrInst::ListLen {
            dst: len_final,
            list: list_pre,
        });
        pre.insts.push(IrInst::StoreSlot {
            slot: plan.idx_slot,
            val: len_final,
        });
        pre.term = IrTerminator::Jump(plan.exit_bb);
    } else {
        let acc_old = fresh_vreg(acc_ty, func);
        let acc_new = fresh_vreg(acc_ty, func);
        let pre = &mut func.blocks[plan.preheader_idx];
        pre.insts.push(IrInst::ListSum {
            dst: sum_dst,
            list: list_pre,
            is_float: false,
            associative: false,
        });
        pre.insts.push(IrInst::LoadSlot {
            dst: acc_old,
            slot: plan.acc_slot,
        });
        pre.insts.push(IrInst::BinOp {
            dst: acc_new,
            op: IrBinOp::Add,
            lhs: acc_old,
            rhs: sum_dst,
        });
        pre.insts.push(IrInst::StoreSlot {
            slot: plan.acc_slot,
            val: acc_new,
        });
        pre.insts.push(IrInst::ListLen {
            dst: len_final,
            list: list_pre,
        });
        pre.insts.push(IrInst::StoreSlot {
            slot: plan.idx_slot,
            val: len_final,
        });
        pre.term = IrTerminator::Jump(plan.exit_bb);
    }

    report.list_sums_vectorized += 1;
    true
}

#[derive(Clone, Default)]
struct QrExpr {
    const_term: i64,
    counter_coeff: i64,
    // (offset, divisor) -> coeff
    rem_terms: BTreeMap<(i64, i64), i64>,
    div_terms: BTreeMap<(i64, i64), i64>,
    // loop-invariant Int VReg -> coeff
    inv_terms: BTreeMap<VReg, i64>,
}

impl QrExpr {
    fn constant(c: i64) -> Self {
        Self {
            const_term: c,
            ..Self::default()
        }
    }

    fn counter() -> Self {
        Self {
            counter_coeff: 1,
            ..Self::default()
        }
    }

    fn inv(v: VReg) -> Self {
        let mut inv_terms = BTreeMap::new();
        inv_terms.insert(v, 1);
        Self {
            inv_terms,
            ..Self::default()
        }
    }

    fn rem(offset: i64, divisor: i64) -> Self {
        let mut rem_terms = BTreeMap::new();
        rem_terms.insert((offset, divisor), 1);
        Self {
            rem_terms,
            ..Self::default()
        }
    }

    fn div(offset: i64, divisor: i64) -> Self {
        let mut div_terms = BTreeMap::new();
        div_terms.insert((offset, divisor), 1);
        Self {
            div_terms,
            ..Self::default()
        }
    }

    fn as_const(&self) -> Option<i64> {
        if self.counter_coeff == 0
            && self.rem_terms.values().all(|&c| c == 0)
            && self.div_terms.values().all(|&c| c == 0)
            && self.inv_terms.values().all(|&c| c == 0)
        {
            Some(self.const_term)
        } else {
            None
        }
    }

    fn as_shifted_counter(&self) -> Option<i64> {
        if self.counter_coeff == 1
            && self.rem_terms.values().all(|&c| c == 0)
            && self.div_terms.values().all(|&c| c == 0)
            && self.inv_terms.values().all(|&c| c == 0)
            && (0..=1_000_000_000).contains(&self.const_term)
        {
            Some(self.const_term)
        } else {
            None
        }
    }

    fn add(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.const_term = out.const_term.wrapping_add(other.const_term);
        out.counter_coeff = out.counter_coeff.wrapping_add(other.counter_coeff);
        for (&k, &v) in &other.rem_terms {
            let e = out.rem_terms.entry(k).or_insert(0);
            *e = e.wrapping_add(v);
        }
        for (&k, &v) in &other.div_terms {
            let e = out.div_terms.entry(k).or_insert(0);
            *e = e.wrapping_add(v);
        }
        for (&k, &v) in &other.inv_terms {
            let e = out.inv_terms.entry(k).or_insert(0);
            *e = e.wrapping_add(v);
        }
        out.prune_zeros();
        out
    }

    fn neg(&self) -> Self {
        self.scale(-1)
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn scale(&self, factor: i64) -> Self {
        let mut out = Self {
            const_term: self.const_term.wrapping_mul(factor),
            counter_coeff: self.counter_coeff.wrapping_mul(factor),
            rem_terms: BTreeMap::new(),
            div_terms: BTreeMap::new(),
            inv_terms: BTreeMap::new(),
        };
        for (&k, &v) in &self.rem_terms {
            let nv = v.wrapping_mul(factor);
            if nv != 0 {
                out.rem_terms.insert(k, nv);
            }
        }
        for (&k, &v) in &self.div_terms {
            let nv = v.wrapping_mul(factor);
            if nv != 0 {
                out.div_terms.insert(k, nv);
            }
        }
        for (&k, &v) in &self.inv_terms {
            let nv = v.wrapping_mul(factor);
            if nv != 0 {
                out.inv_terms.insert(k, nv);
            }
        }
        out
    }

    fn prune_zeros(&mut self) {
        self.rem_terms.retain(|_, v| *v != 0);
        self.div_terms.retain(|_, v| *v != 0);
        self.inv_terms.retain(|_, v| *v != 0);
    }
}

/// Exact O(1) closed-form reduction for counted unit-step loops accumulating
/// integer linear combinations of constants, invariant integers, `i`,
/// `(i + offset) % D`, and `(i + offset) / D` over non-negative ranges within
/// `[0, 2^31 - 1]` (with a runtime guard falling back to the original loop).
fn reduce_quotient_remainder_sums(func: &mut IrFunction, report: &mut OptimizationReport) {
    for _ in 0..8 {
        if !reduce_one_qr_sum(func, report) {
            break;
        }
    }
}

fn reduce_one_qr_sum(func: &mut IrFunction, report: &mut OptimizationReport) -> bool {
    let n = func.blocks.len();
    if n < 3 {
        return false;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return false;
    }

    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_block.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_block.insert(dst, Some(b_idx));
            }
            if let IrInst::ConstInt { dst, value } = *inst {
                const_ints.insert(dst, value);
            }
        }
    }
    const_ints.retain(|r, _| def_counts.get(r) == Some(&1));

    #[derive(Clone)]
    enum QrVal {
        Pure(QrExpr),
        AccPlus(SlotId, QrExpr),
    }

    struct QrPlan {
        preheader_idx: usize,
        header_idx: usize,
        exit_bb: BlockId,
        counter_slot: SlotId,
        cont_op: IrBinOp,
        limit_vreg: Option<VReg>,
        limit_const: Option<i64>,
        acc_deltas: Vec<(SlotId, QrExpr)>,
        max_offset: i64,
    }

    let mut chosen: Option<QrPlan> = None;

    'search: for header_idx in 0..n {
        let header = &func.blocks[header_idx];
        if header.id == BlockId(0) {
            continue;
        }
        let IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        } = header.term
        else {
            continue;
        };

        let is_single_body = |bb: BlockId| -> Option<usize> {
            let &idx = indices.get(&bb)?;
            if idx != header_idx
                && preds[idx].len() == 1
                && preds[idx][0] == header_idx
                && func.blocks[idx].term == IrTerminator::Jump(header.id)
            {
                Some(idx)
            } else {
                None
            }
        };
        let (body_idx, exit_bb, inverted) = if let Some(bi) = is_single_body(then_bb) {
            (bi, else_bb, false)
        } else if let Some(bi) = is_single_body(else_bb) {
            (bi, then_bb, true)
        } else {
            continue;
        };

        if preds[header_idx].len() != 2 {
            continue;
        }
        let preheader_idx = if preds[header_idx][0] == body_idx {
            preds[header_idx][1]
        } else if preds[header_idx][1] == body_idx {
            preds[header_idx][0]
        } else {
            continue;
        };
        if func.blocks[preheader_idx].term != IrTerminator::Jump(header.id) {
            continue;
        }
        if !dom[preheader_idx][indices[&BlockId(0)]] || !dom[body_idx][header_idx] {
            continue;
        }

        let live_header: Vec<&IrInst> = header
            .insts
            .iter()
            .filter(|i| !matches!(i, IrInst::Nop))
            .collect();
        let (counter_slot, raw_op, limit_vreg, limit_const) = match live_header.as_slice() {
            [
                IrInst::LoadSlot {
                    dst: i_reg,
                    slot: c_slot,
                },
                IrInst::BinOp {
                    dst: test,
                    op,
                    lhs,
                    rhs,
                },
            ] if *test == cond && !is_float_inst(&func.vreg_types, live_header[1]) => {
                let (norm_op, lim_r) = if *lhs == *i_reg {
                    (*op, *rhs)
                } else if *rhs == *i_reg {
                    let Some(flipped) = flip_cmp_op(*op) else {
                        continue;
                    };
                    (flipped, *lhs)
                } else {
                    continue;
                };
                let inv = def_counts.get(&lim_r) == Some(&1)
                    && match def_block.get(&lim_r) {
                        Some(None) => true,
                        Some(Some(db)) => dom[preheader_idx][*db],
                        None => false,
                    };
                if !inv {
                    continue;
                }
                (*c_slot, norm_op, Some(lim_r), const_ints.get(&lim_r).copied())
            }
            [
                IrInst::LoadSlot {
                    dst: i_reg,
                    slot: c_slot,
                },
                IrInst::ConstInt {
                    dst: c_dst,
                    value: c_val,
                },
                IrInst::BinOp {
                    dst: test,
                    op,
                    lhs,
                    rhs,
                },
            ] if *test == cond && !is_float_inst(&func.vreg_types, live_header[2]) => {
                let norm_op = if *lhs == *i_reg && *rhs == *c_dst {
                    *op
                } else if *rhs == *i_reg && *lhs == *c_dst {
                    let Some(flipped) = flip_cmp_op(*op) else {
                        continue;
                    };
                    flipped
                } else {
                    continue;
                };
                (*c_slot, norm_op, None, Some(*c_val))
            }
            _ => continue,
        };

        let Some(cont_op) = (if inverted {
            negate_cmp_op(raw_op)
        } else {
            Some(raw_op)
        }) else {
            continue;
        };
        if !matches!(cont_op, IrBinOp::Lt | IrBinOp::Lte) {
            continue;
        }
        if func.slots.get(counter_slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
            continue;
        }
        if let Some(lv) = limit_vreg
            && is_float_vreg(&func.vreg_types, lv)
        {
            continue;
        }

        let body = &func.blocks[body_idx];
        if body.insts.is_empty() || body.insts.len() > 64 {
            continue;
        }

        // Verify no body VReg escapes outside `body`.
        let body_defs: HashSet<VReg> = body.insts.iter().filter_map(IrInst::dst).collect();
        let used_outside = func.blocks.iter().enumerate().any(|(bi, blk)| {
            if bi == body_idx {
                return false;
            }
            blk.insts
                .iter()
                .any(|inst| inst_operands_readonly(inst).iter().any(|r| body_defs.contains(r)))
                || match blk.term {
                    IrTerminator::Branch { cond, .. } => body_defs.contains(&cond),
                    IrTerminator::Return(Some(r)) => body_defs.contains(&r),
                    _ => false,
                }
        });
        if used_outside {
            continue;
        }

        let mut acc_slots: BTreeSet<SlotId> = BTreeSet::new();
        for inst in &body.insts {
            if let IrInst::StoreSlot { slot, .. } = *inst
                && slot != counter_slot
            {
                acc_slots.insert(slot);
            }
        }
        if acc_slots.is_empty() || acc_slots.len() > 4 {
            continue;
        }
        if !acc_slots
            .iter()
            .all(|s| func.slots.get(s.0 as usize).map(|(_, t)| *t) == Some(IrType::Int))
        {
            continue;
        }

        let mut slot_state: HashMap<SlotId, QrVal> = HashMap::new();
        slot_state.insert(counter_slot, QrVal::Pure(QrExpr::counter()));
        for &s in &acc_slots {
            slot_state.insert(s, QrVal::AccPlus(s, QrExpr::default()));
        }
        let mut vreg_state: HashMap<VReg, QrVal> = HashMap::new();

        for inst in &body.insts {
            if is_float_inst(&func.vreg_types, inst) {
                continue 'search;
            }
            let resolve = |r: VReg, vs: &HashMap<VReg, QrVal>| -> Option<QrVal> {
                if let Some(v) = vs.get(&r) {
                    return Some(v.clone());
                }
                if let Some(&c) = const_ints.get(&r) {
                    return Some(QrVal::Pure(QrExpr::constant(c)));
                }
                if func.vreg_types.get(r.0 as usize) == Some(&IrType::Int)
                    && def_counts.get(&r) == Some(&1)
                    && match def_block.get(&r) {
                        Some(None) => true,
                        Some(Some(db)) => dom[preheader_idx][*db],
                        None => false,
                    }
                {
                    return Some(QrVal::Pure(QrExpr::inv(r)));
                }
                None
            };

            match *inst {
                IrInst::Nop => {}
                IrInst::ConstInt { dst, value } => {
                    vreg_state.insert(dst, QrVal::Pure(QrExpr::constant(value)));
                }
                IrInst::Copy { dst, src } => {
                    let Some(v) = resolve(src, &vreg_state) else {
                        continue 'search;
                    };
                    vreg_state.insert(dst, v);
                }
                IrInst::LoadSlot { dst, slot } => {
                    let Some(v) = slot_state.get(&slot).cloned() else {
                        continue 'search;
                    };
                    vreg_state.insert(dst, v);
                }
                IrInst::StoreSlot { slot, val } => {
                    let Some(v) = resolve(val, &vreg_state) else {
                        continue 'search;
                    };
                    if slot == counter_slot {
                        if !matches!(v, QrVal::Pure(_)) {
                            continue 'search;
                        }
                        slot_state.insert(slot, v);
                    } else {
                        match &v {
                            QrVal::AccPlus(src_slot, _) if *src_slot == slot => {
                                slot_state.insert(slot, v);
                            }
                            _ => continue 'search,
                        }
                    }
                }
                IrInst::UnaryOp {
                    dst,
                    op: IrUnaryOp::Neg,
                    src,
                } => {
                    let Some(QrVal::Pure(e)) = resolve(src, &vreg_state) else {
                        continue 'search;
                    };
                    vreg_state.insert(dst, QrVal::Pure(e.neg()));
                }
                IrInst::BinOp { dst, op, lhs, rhs } => {
                    let (Some(lv), Some(rv)) = (resolve(lhs, &vreg_state), resolve(rhs, &vreg_state))
                    else {
                        continue 'search;
                    };
                    let res = match op {
                        IrBinOp::Add => match (lv, rv) {
                            (QrVal::Pure(a), QrVal::Pure(b)) => QrVal::Pure(a.add(&b)),
                            (QrVal::AccPlus(s, a), QrVal::Pure(b))
                            | (QrVal::Pure(b), QrVal::AccPlus(s, a)) => QrVal::AccPlus(s, a.add(&b)),
                            _ => continue 'search,
                        },
                        IrBinOp::Sub => match (lv, rv) {
                            (QrVal::Pure(a), QrVal::Pure(b)) => QrVal::Pure(a.sub(&b)),
                            (QrVal::AccPlus(s, a), QrVal::Pure(b)) => QrVal::AccPlus(s, a.sub(&b)),
                            _ => continue 'search,
                        },
                        IrBinOp::Mul => match (lv, rv) {
                            (QrVal::Pure(a), QrVal::Pure(b)) => {
                                if let Some(c) = a.as_const() {
                                    QrVal::Pure(b.scale(c))
                                } else if let Some(c) = b.as_const() {
                                    QrVal::Pure(a.scale(c))
                                } else {
                                    continue 'search;
                                }
                            }
                            _ => continue 'search,
                        },
                        IrBinOp::Mod | IrBinOp::Div => match (lv, rv) {
                            (QrVal::Pure(a), QrVal::Pure(b)) => {
                                let Some(d) = b.as_const() else {
                                    continue 'search;
                                };
                                if !(1..=1_000_000_000).contains(&d) {
                                    continue 'search;
                                }
                                let Some(offset) = a.as_shifted_counter() else {
                                    continue 'search;
                                };
                                if op == IrBinOp::Mod {
                                    QrVal::Pure(QrExpr::rem(offset, d))
                                } else {
                                    QrVal::Pure(QrExpr::div(offset, d))
                                }
                            }
                            _ => continue 'search,
                        },
                        _ => continue 'search,
                    };
                    vreg_state.insert(dst, res);
                }
                _ => continue 'search,
            }
        }

        // Verify counter advances strictly by `+1`.
        let ctr_ok = matches!(
            slot_state.get(&counter_slot),
            Some(QrVal::Pure(e)) if e.as_shifted_counter() == Some(1)
        );
        if !ctr_ok {
            continue;
        }

        let mut acc_deltas = Vec::with_capacity(acc_slots.len());
        let mut has_qr_terms = false;
        let mut max_offset = 0i64;
        for &s in &acc_slots {
            let Some(QrVal::AccPlus(src_s, mut expr)) = slot_state.get(&s).cloned() else {
                continue 'search;
            };
            if src_s != s {
                continue 'search;
            }
            expr.prune_zeros();
            if !expr.rem_terms.is_empty() || !expr.div_terms.is_empty() {
                has_qr_terms = true;
            }
            for &(off, _) in expr.rem_terms.keys().chain(expr.div_terms.keys()) {
                if off > max_offset {
                    max_offset = off;
                }
            }
            acc_deltas.push((s, expr));
        }

        // Preserve tiny constant non-QR loops (<= 64, e.g. `countedTen`) for static budget proofs.
        if let Some(c) = limit_const
            && c <= 64
            && !has_qr_terms
        {
            continue;
        }

        chosen = Some(QrPlan {
            preheader_idx,
            header_idx,
            exit_bb,
            counter_slot,
            cont_op,
            limit_vreg,
            limit_const,
            acc_deltas,
            max_offset,
        });
        break;
    }

    let Some(plan) = chosen else {
        return false;
    };

    let header_id = func.blocks[plan.header_idx].id;
    let max_bid = func.blocks.iter().map(|b| b.id.0).max().unwrap_or(0);
    let fast_id = BlockId(max_bid + 1);

    let fresh_vreg = |ty: IrType, func: &mut IrFunction| -> VReg {
        let r = VReg(func.vreg_types.len() as u32);
        func.vreg_types.push(ty);
        r
    };

    let limit_v = if let Some(lv) = plan.limit_vreg {
        lv
    } else {
        let lv = fresh_vreg(IrType::Int, func);
        func.blocks[plan.preheader_idx].insts.push(IrInst::ConstInt {
            dst: lv,
            value: plan.limit_const.unwrap(),
        });
        lv
    };

    // Runtime guard in preheader:
    // `start >= 0 && limit >= start && limit <= max_limit`
    // where `max_limit = (2^31 - 1) - max_offset` (or `- 1` for inclusive `<=`)
    // so `0 <= a <= b <= 2^31 - 1 - max_offset` and ZERO intermediate products overflow `i64`.
    let max_limit = if plan.cont_op == IrBinOp::Lte {
        2_147_483_646i64 - plan.max_offset
    } else {
        2_147_483_647i64 - plan.max_offset
    };

    let a_v = fresh_vreg(IrType::Int, func);
    let zero_v = fresh_vreg(IrType::Int, func);
    let max_lim_v = fresh_vreg(IrType::Int, func);
    let a_nonneg = fresh_vreg(IrType::Bool, func);
    let lim_ge_a = fresh_vreg(IrType::Bool, func);
    let lim_le_max = fresh_vreg(IrType::Bool, func);
    let ok1 = fresh_vreg(IrType::Bool, func);
    let ok = fresh_vreg(IrType::Bool, func);

    {
        let pre = &mut func.blocks[plan.preheader_idx];
        pre.insts.push(IrInst::LoadSlot {
            dst: a_v,
            slot: plan.counter_slot,
        });
        pre.insts.push(IrInst::ConstInt {
            dst: zero_v,
            value: 0,
        });
        pre.insts.push(IrInst::ConstInt {
            dst: max_lim_v,
            value: max_limit,
        });
        pre.insts.push(IrInst::BinOp {
            dst: a_nonneg,
            op: IrBinOp::Gte,
            lhs: a_v,
            rhs: zero_v,
        });
        pre.insts.push(IrInst::BinOp {
            dst: lim_ge_a,
            op: IrBinOp::Gte,
            lhs: limit_v,
            rhs: a_v,
        });
        pre.insts.push(IrInst::BinOp {
            dst: lim_le_max,
            op: IrBinOp::Lte,
            lhs: limit_v,
            rhs: max_lim_v,
        });
        pre.insts.push(IrInst::BinOp {
            dst: ok1,
            op: IrBinOp::And,
            lhs: a_nonneg,
            rhs: lim_ge_a,
        });
        pre.insts.push(IrInst::BinOp {
            dst: ok,
            op: IrBinOp::And,
            lhs: ok1,
            rhs: lim_le_max,
        });
        pre.term = IrTerminator::Branch {
            cond: ok,
            then_bb: fast_id,
            else_bb: header_id,
        };
    }

    // Build O(1) closed-form block `fast_id`.
    let mut insts: Vec<IrInst> = Vec::new();
    let emit_const = |val: i64, insts: &mut Vec<IrInst>, func: &mut IrFunction| -> VReg {
        let r = VReg(func.vreg_types.len() as u32);
        func.vreg_types.push(IrType::Int);
        insts.push(IrInst::ConstInt { dst: r, value: val });
        r
    };
    let emit_bin = |op: IrBinOp,
                    lhs: VReg,
                    rhs: VReg,
                    insts: &mut Vec<IrInst>,
                    func: &mut IrFunction|
     -> VReg {
        let r = VReg(func.vreg_types.len() as u32);
        func.vreg_types.push(IrType::Int);
        insts.push(IrInst::BinOp {
            dst: r,
            op,
            lhs,
            rhs,
        });
        r
    };

    // Exclusive upper bound `b` and trip count `n_val = b - a`.
    let b_v = if plan.cont_op == IrBinOp::Lte {
        let one = emit_const(1, &mut insts, func);
        emit_bin(IrBinOp::Add, limit_v, one, &mut insts, func)
    } else {
        limit_v
    };
    let n_v = emit_bin(IrBinOp::Sub, b_v, a_v, &mut insts, func);

    // Lazy cached `sum_i = n * a + n * (n - 1) / 2`.
    let mut cached_sum_i: Option<VReg> = None;
    let mut get_sum_i = |insts: &mut Vec<IrInst>, func: &mut IrFunction| -> VReg {
        if let Some(r) = cached_sum_i {
            return r;
        }
        let one = emit_const(1, insts, func);
        let two = emit_const(2, insts, func);
        let nm1 = emit_bin(IrBinOp::Sub, n_v, one, insts, func);
        let n_nm1 = emit_bin(IrBinOp::Mul, n_v, nm1, insts, func);
        let tri_n = emit_bin(IrBinOp::Div, n_nm1, two, insts, func);
        let na = emit_bin(IrBinOp::Mul, n_v, a_v, insts, func);
        let si = emit_bin(IrBinOp::Add, na, tri_n, insts, func);
        cached_sum_i = Some(si);
        si
    };

    // Helper: `S_rem(m, d) = (m / d) * (d * (d - 1) / 2) + ((m % d) * ((m % d) - 1) / 2)`.
    let emit_s_rem = |m_v: VReg, d: i64, insts: &mut Vec<IrInst>, func: &mut IrFunction| -> VReg {
        let d_v = emit_const(d, insts, func);
        let q = emit_bin(IrBinOp::Div, m_v, d_v, insts, func);
        let r = emit_bin(IrBinOp::Mod, m_v, d_v, insts, func);
        let tri_d = emit_const((d * (d - 1)) / 2, insts, func);
        let full = emit_bin(IrBinOp::Mul, q, tri_d, insts, func);
        let one = emit_const(1, insts, func);
        let two = emit_const(2, insts, func);
        let rm1 = emit_bin(IrBinOp::Sub, r, one, insts, func);
        let r_rm1 = emit_bin(IrBinOp::Mul, r, rm1, insts, func);
        let partial = emit_bin(IrBinOp::Div, r_rm1, two, insts, func);
        emit_bin(IrBinOp::Add, full, partial, insts, func)
    };

    let mut cached_rem: HashMap<(i64, i64), VReg> = HashMap::new();
    let mut cached_div: HashMap<(i64, i64), VReg> = HashMap::new();

    let scale_and_add = |acc_opt: &mut Option<VReg>,
                         term_v: VReg,
                         coeff: i64,
                         insts: &mut Vec<IrInst>,
                         func: &mut IrFunction| {
        if coeff == 0 {
            return;
        }
        let scaled = if coeff == 1 {
            term_v
        } else if coeff == -1 {
            let neg = VReg(func.vreg_types.len() as u32);
            func.vreg_types.push(IrType::Int);
            insts.push(IrInst::UnaryOp {
                dst: neg,
                op: IrUnaryOp::Neg,
                src: term_v,
            });
            neg
        } else {
            let cv = emit_const(coeff, insts, func);
            emit_bin(IrBinOp::Mul, term_v, cv, insts, func)
        };
        *acc_opt = Some(match *acc_opt {
            None => scaled,
            Some(prev) => emit_bin(IrBinOp::Add, prev, scaled, insts, func),
        });
    };

    for (acc_slot, expr) in &plan.acc_deltas {
        let mut delta_opt: Option<VReg> = None;

        if expr.const_term != 0 {
            scale_and_add(&mut delta_opt, n_v, expr.const_term, &mut insts, func);
        }
        if expr.counter_coeff != 0 {
            let si = get_sum_i(&mut insts, func);
            scale_and_add(&mut delta_opt, si, expr.counter_coeff, &mut insts, func);
        }
        for (&inv_v, &coeff) in &expr.inv_terms {
            if coeff == 0 {
                continue;
            }
            let n_inv = emit_bin(IrBinOp::Mul, n_v, inv_v, &mut insts, func);
            scale_and_add(&mut delta_opt, n_inv, coeff, &mut insts, func);
        }
        for (&(offset, d), &coeff) in &expr.rem_terms {
            if coeff == 0 || d == 1 {
                continue;
            }
            let rem_sum = if let Some(&cached) = cached_rem.get(&(offset, d)) {
                cached
            } else {
                let (a_s, b_s) = if offset == 0 {
                    (a_v, b_v)
                } else {
                    let off_v = emit_const(offset, &mut insts, func);
                    (
                        emit_bin(IrBinOp::Add, a_v, off_v, &mut insts, func),
                        emit_bin(IrBinOp::Add, b_v, off_v, &mut insts, func),
                    )
                };
                let sr_b = emit_s_rem(b_s, d, &mut insts, func);
                let sr_a = emit_s_rem(a_s, d, &mut insts, func);
                let diff = emit_bin(IrBinOp::Sub, sr_b, sr_a, &mut insts, func);
                cached_rem.insert((offset, d), diff);
                diff
            };
            scale_and_add(&mut delta_opt, rem_sum, coeff, &mut insts, func);
        }
        for (&(offset, d), &coeff) in &expr.div_terms {
            if coeff == 0 {
                continue;
            }
            let div_sum = if let Some(&cached) = cached_div.get(&(offset, d)) {
                cached
            } else {
                let si = get_sum_i(&mut insts, func);
                let si_shifted = if offset == 0 {
                    si
                } else {
                    let off_v = emit_const(offset, &mut insts, func);
                    let n_off = emit_bin(IrBinOp::Mul, n_v, off_v, &mut insts, func);
                    emit_bin(IrBinOp::Add, si, n_off, &mut insts, func)
                };
                let q_sum = if d == 1 {
                    si_shifted
                } else {
                    let rem_sum = if let Some(&cached) = cached_rem.get(&(offset, d)) {
                        cached
                    } else {
                        let (a_s, b_s) = if offset == 0 {
                            (a_v, b_v)
                        } else {
                            let off_v = emit_const(offset, &mut insts, func);
                            (
                                emit_bin(IrBinOp::Add, a_v, off_v, &mut insts, func),
                                emit_bin(IrBinOp::Add, b_v, off_v, &mut insts, func),
                            )
                        };
                        let sr_b = emit_s_rem(b_s, d, &mut insts, func);
                        let sr_a = emit_s_rem(a_s, d, &mut insts, func);
                        let diff = emit_bin(IrBinOp::Sub, sr_b, sr_a, &mut insts, func);
                        cached_rem.insert((offset, d), diff);
                        diff
                    };
                    let numer = emit_bin(IrBinOp::Sub, si_shifted, rem_sum, &mut insts, func);
                    let d_v = emit_const(d, &mut insts, func);
                    emit_bin(IrBinOp::Div, numer, d_v, &mut insts, func)
                };
                cached_div.insert((offset, d), q_sum);
                q_sum
            };
            scale_and_add(&mut delta_opt, div_sum, coeff, &mut insts, func);
        }

        if let Some(delta_v) = delta_opt {
            let acc_old = VReg(func.vreg_types.len() as u32);
            func.vreg_types.push(IrType::Int);
            insts.push(IrInst::LoadSlot {
                dst: acc_old,
                slot: *acc_slot,
            });
            let acc_new = emit_bin(IrBinOp::Add, acc_old, delta_v, &mut insts, func);
            insts.push(IrInst::StoreSlot {
                slot: *acc_slot,
                val: acc_new,
            });
        }
    }

    insts.push(IrInst::StoreSlot {
        slot: plan.counter_slot,
        val: b_v,
    });

    func.blocks.insert(
        plan.header_idx,
        IrBlock {
            id: fast_id,
            label: format!("qr_fast_{}", fast_id.0),
            insts,
            term: IrTerminator::Jump(plan.exit_bb),
        },
    );

    report.qr_sums_reduced += 1;
    true
}

/// Exact O(log N) wrapping 2^64 matrix-exponentiation acceleration for pure
/// single-body counted loops updating coupled integer state slots via affine
/// linear recurrences (`Add`, `Sub`, `Mul` by constant, `Neg`) with unit
/// count-up (`+1`) or countdown (`-1`) counter step. Preserves small constant
/// count-up loops (<= 64) for static budget step proofs and falls back to the
/// original loop if trip count subtraction overflows `i64`.
fn accelerate_affine_recurrences(func: &mut IrFunction, report: &mut OptimizationReport) {
    for _ in 0..8 {
        if !accelerate_one_affine_recurrence(func, report) {
            break;
        }
    }
}

fn flip_cmp_op(op: IrBinOp) -> Option<IrBinOp> {
    match op {
        IrBinOp::Lt => Some(IrBinOp::Gt),
        IrBinOp::Lte => Some(IrBinOp::Gte),
        IrBinOp::Gt => Some(IrBinOp::Lt),
        IrBinOp::Gte => Some(IrBinOp::Lte),
        IrBinOp::Eq => Some(IrBinOp::Eq),
        IrBinOp::Neq => Some(IrBinOp::Neq),
        _ => None,
    }
}

fn negate_cmp_op(op: IrBinOp) -> Option<IrBinOp> {
    match op {
        IrBinOp::Lt => Some(IrBinOp::Gte),
        IrBinOp::Lte => Some(IrBinOp::Gt),
        IrBinOp::Gt => Some(IrBinOp::Lte),
        IrBinOp::Gte => Some(IrBinOp::Lt),
        IrBinOp::Eq => Some(IrBinOp::Neq),
        IrBinOp::Neq => Some(IrBinOp::Eq),
        _ => None,
    }
}

fn accelerate_one_affine_recurrence(func: &mut IrFunction, report: &mut OptimizationReport) -> bool {
    let n = func.blocks.len();
    if n < 3 {
        return false;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return false;
    }

    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_block.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_block.insert(dst, Some(b_idx));
            }
            if let IrInst::ConstInt { dst, value } = *inst {
                const_ints.insert(dst, value);
            }
        }
    }

    struct AffinePlan {
        preheader_idx: usize,
        header_idx: usize,
        exit_bb: BlockId,
        counter_slot: SlotId,
        state_slots: Vec<SlotId>,
        cont_op: IrBinOp,
        step: i64,
        limit_vreg: Option<VReg>,
        limit_const: Option<i64>,
        // `k` rows of length `k + 2`: [state_0..state_{k-1}, counter, const]
        matrix: Vec<Vec<i64>>,
        // Compile-time initial values [state_0..state_{k-1}, counter, 1] when statically known.
        const_inits: Option<Vec<i64>>,
    }

    let mut plan: Option<AffinePlan> = None;

    'search: for header_idx in 0..n {
        let header = &func.blocks[header_idx];
        if header.id == BlockId(0) {
            continue;
        }
        let IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        } = header.term
        else {
            continue;
        };

        // Determine which arm is the single-block loop body and which is exit_bb.
        let is_single_body = |bb: BlockId| -> Option<usize> {
            let &idx = indices.get(&bb)?;
            if idx != header_idx
                && preds[idx].len() == 1
                && preds[idx][0] == header_idx
                && func.blocks[idx].term == IrTerminator::Jump(header.id)
            {
                Some(idx)
            } else {
                None
            }
        };

        let (body_idx, exit_bb, inverted) = if let Some(bi) = is_single_body(then_bb) {
            (bi, else_bb, false)
        } else if let Some(bi) = is_single_body(else_bb) {
            (bi, then_bb, true)
        } else {
            continue;
        };

        if preds[header_idx].len() != 2 {
            continue;
        }
        let preheader_idx = if preds[header_idx][0] == body_idx {
            preds[header_idx][1]
        } else if preds[header_idx][1] == body_idx {
            preds[header_idx][0]
        } else {
            continue;
        };
        if func.blocks[preheader_idx].term != IrTerminator::Jump(header.id) {
            continue;
        }
        if !dom[preheader_idx][indices[&BlockId(0)]] || !dom[body_idx][header_idx] {
            continue;
        }

        let live_header: Vec<&IrInst> = header
            .insts
            .iter()
            .filter(|i| !matches!(i, IrInst::Nop))
            .collect();
        let (counter_slot, raw_op, limit_vreg, limit_const) = match live_header.as_slice() {
            [
                IrInst::LoadSlot {
                    dst: i_reg,
                    slot: c_slot,
                },
                IrInst::BinOp {
                    dst: test,
                    op,
                    lhs,
                    rhs,
                },
            ] if *test == cond && !is_float_inst(&func.vreg_types, live_header[1]) => {
                let (norm_op, lim_r) = if *lhs == *i_reg {
                    (*op, *rhs)
                } else if *rhs == *i_reg {
                    let Some(flipped) = flip_cmp_op(*op) else {
                        continue;
                    };
                    (flipped, *lhs)
                } else {
                    continue;
                };
                let inv = def_counts.get(&lim_r) == Some(&1)
                    && match def_block.get(&lim_r) {
                        Some(None) => true,
                        Some(Some(db)) => dom[preheader_idx][*db],
                        None => false,
                    };
                if !inv {
                    continue;
                }
                (*c_slot, norm_op, Some(lim_r), const_ints.get(&lim_r).copied())
            }
            [
                IrInst::LoadSlot {
                    dst: i_reg,
                    slot: c_slot,
                },
                IrInst::ConstInt {
                    dst: c_dst,
                    value: c_val,
                },
                IrInst::BinOp {
                    dst: test,
                    op,
                    lhs,
                    rhs,
                },
            ] if *test == cond && !is_float_inst(&func.vreg_types, live_header[2]) => {
                let norm_op = if *lhs == *i_reg && *rhs == *c_dst {
                    *op
                } else if *rhs == *i_reg && *lhs == *c_dst {
                    let Some(flipped) = flip_cmp_op(*op) else {
                        continue;
                    };
                    flipped
                } else {
                    continue;
                };
                (*c_slot, norm_op, None, Some(*c_val))
            }
            _ => continue,
        };

        let Some(cont_op) = (if inverted {
            negate_cmp_op(raw_op)
        } else {
            Some(raw_op)
        }) else {
            continue;
        };
        if !matches!(
            cont_op,
            IrBinOp::Lt | IrBinOp::Lte | IrBinOp::Gt | IrBinOp::Gte | IrBinOp::Neq
        ) {
            continue;
        }
        if func.slots.get(counter_slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
            continue;
        }
        if let Some(lv) = limit_vreg
            && is_float_vreg(&func.vreg_types, lv)
        {
            continue;
        }

        let body = &func.blocks[body_idx];
        if body.insts.is_empty() || body.insts.len() > 40 {
            continue;
        }

        // Collect all slots written in the loop body.
        let mut state_slots: Vec<SlotId> = Vec::new();
        for inst in &body.insts {
            if let IrInst::StoreSlot { slot, .. } = *inst {
                if slot != counter_slot && !state_slots.contains(&slot) {
                    state_slots.push(slot);
                }
            }
        }
        let k = state_slots.len();
        if !(1..=4).contains(&k) {
            continue;
        }
        if !state_slots
            .iter()
            .all(|s| func.slots.get(s.0 as usize).map(|(_, t)| *t) == Some(IrType::Int))
        {
            continue;
        }

        // Verify no body VReg escapes outside `body`.
        let body_defs: HashSet<VReg> = body.insts.iter().filter_map(IrInst::dst).collect();
        let used_outside = func.blocks.iter().enumerate().any(|(bi, blk)| {
            if bi == body_idx {
                return false;
            }
            blk.insts
                .iter()
                .any(|inst| inst_operands_readonly(inst).iter().any(|r| body_defs.contains(r)))
                || match blk.term {
                    IrTerminator::Branch { cond, .. } => body_defs.contains(&cond),
                    IrTerminator::Return(Some(r)) => body_defs.contains(&r),
                    _ => false,
                }
        });
        if used_outside {
            continue;
        }

        // Symbolically evaluate one iteration into exact affine vectors of length `d = k + 2`.
        let d = k + 2;
        let mut slot_vec: HashMap<SlotId, Vec<i64>> = HashMap::new();
        for (idx, &s) in state_slots.iter().enumerate() {
            let mut v = vec![0i64; d];
            v[idx] = 1;
            slot_vec.insert(s, v);
        }
        let mut ctr_v = vec![0i64; d];
        ctr_v[k] = 1;
        slot_vec.insert(counter_slot, ctr_v);

        let mut vreg_vec: HashMap<VReg, Vec<i64>> = HashMap::new();
        for inst in &body.insts {
            if is_float_inst(&func.vreg_types, inst) {
                continue 'search;
            }
            let resolve = |r: VReg, map: &HashMap<VReg, Vec<i64>>| -> Option<Vec<i64>> {
                if let Some(v) = map.get(&r) {
                    return Some(v.clone());
                }
                if let Some(&c) = const_ints.get(&r) {
                    let mut v = vec![0i64; d];
                    v[k + 1] = c;
                    return Some(v);
                }
                None
            };
            match *inst {
                IrInst::Nop => {}
                IrInst::ConstInt { dst, value } => {
                    let mut v = vec![0i64; d];
                    v[k + 1] = value;
                    vreg_vec.insert(dst, v);
                }
                IrInst::Copy { dst, src } => {
                    let Some(v) = resolve(src, &vreg_vec) else {
                        continue 'search;
                    };
                    vreg_vec.insert(dst, v);
                }
                IrInst::LoadSlot { dst, slot } => {
                    let Some(v) = slot_vec.get(&slot) else {
                        continue 'search;
                    };
                    vreg_vec.insert(dst, v.clone());
                }
                IrInst::StoreSlot { slot, val } => {
                    let Some(v) = resolve(val, &vreg_vec) else {
                        continue 'search;
                    };
                    slot_vec.insert(slot, v);
                }
                IrInst::UnaryOp {
                    dst,
                    op: IrUnaryOp::Neg,
                    src,
                } => {
                    let Some(mut v) = resolve(src, &vreg_vec) else {
                        continue 'search;
                    };
                    for x in &mut v {
                        *x = x.wrapping_neg();
                    }
                    vreg_vec.insert(dst, v);
                }
                IrInst::BinOp { dst, op, lhs, rhs } => {
                    let (Some(lv), Some(rv)) = (resolve(lhs, &vreg_vec), resolve(rhs, &vreg_vec))
                    else {
                        continue 'search;
                    };
                    let res = match op {
                        IrBinOp::Add => (0..d).map(|j| lv[j].wrapping_add(rv[j])).collect(),
                        IrBinOp::Sub => (0..d).map(|j| lv[j].wrapping_sub(rv[j])).collect(),
                        IrBinOp::Mul => {
                            let l_const = lv[..=k].iter().all(|&x| x == 0);
                            let r_const = rv[..=k].iter().all(|&x| x == 0);
                            if l_const {
                                let c = lv[k + 1];
                                (0..d).map(|j| rv[j].wrapping_mul(c)).collect()
                            } else if r_const {
                                let c = rv[k + 1];
                                (0..d).map(|j| lv[j].wrapping_mul(c)).collect()
                            } else {
                                continue 'search;
                            }
                        }
                        _ => continue 'search,
                    };
                    vreg_vec.insert(dst, res);
                }
                _ => continue 'search,
            }
        }

        // Verify counter advances strictly by `+1` or `-1` matching the continue condition.
        let mut expected_up = vec![0i64; d];
        expected_up[k] = 1;
        expected_up[k + 1] = 1;
        let mut expected_down = vec![0i64; d];
        expected_down[k] = 1;
        expected_down[k + 1] = -1;

        let step = if slot_vec.get(&counter_slot) == Some(&expected_up)
            && matches!(cont_op, IrBinOp::Lt | IrBinOp::Lte | IrBinOp::Neq)
        {
            1i64
        } else if slot_vec.get(&counter_slot) == Some(&expected_down)
            && matches!(cont_op, IrBinOp::Gt | IrBinOp::Gte | IrBinOp::Neq)
        {
            -1i64
        } else {
            continue;
        };

        // Inspect whether the preheader directly initializes all loop slots to compile-time
        // constants, enabling exact O(log N) compile-time matrix evaluation (matching LLVM
        // ScalarEvolution constant folding on constant-bound affine loops).
        let const_init_slots = |pre_idx: usize| -> Option<Vec<i64>> {
            let mut slot_vals: HashMap<SlotId, Option<i64>> = HashMap::new();
            let mut local_vregs: HashMap<VReg, i64> = const_ints.clone();
            for inst in &func.blocks[pre_idx].insts {
                match *inst {
                    IrInst::ConstInt { dst, value } => {
                        local_vregs.insert(dst, value);
                    }
                    IrInst::Copy { dst, src } => {
                        if let Some(&v) = local_vregs.get(&src) {
                            local_vregs.insert(dst, v);
                        } else {
                            local_vregs.remove(&dst);
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        slot_vals.insert(slot, local_vregs.get(&val).copied());
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if let Some(Some(v)) = slot_vals.get(&slot) {
                            local_vregs.insert(dst, *v);
                        } else {
                            local_vregs.remove(&dst);
                        }
                    }
                    _ => {
                        if let Some(dst) = inst.dst() {
                            local_vregs.remove(&dst);
                        }
                    }
                }
            }
            let mut init = Vec::with_capacity(k + 2);
            for &s in &state_slots {
                init.push((*slot_vals.get(&s)?)?);
            }
            init.push((*slot_vals.get(&counter_slot)?)?);
            init.push(1);
            Some(init)
        };

        let const_inits = if limit_const.is_some() {
            const_init_slots(preheader_idx)
        } else {
            None
        };

        // Preserve small constant-bound count-up loops (<= 64) for static budget proofs,
        // and keep non-constant single-slot count-up loops untouched unless countdown
        // (e.g. tailSum) or compile-time constant-foldable with large constant trip count.
        if step == 1 {
            if let Some(c) = limit_const
                && c <= 64
            {
                continue;
            }
            if k < 2 && const_inits.is_none() {
                continue;
            }
        }

        let matrix: Vec<Vec<i64>> = state_slots.iter().map(|s| slot_vec[s].clone()).collect();

        plan = Some(AffinePlan {
            preheader_idx,
            header_idx,
            exit_bb,
            counter_slot,
            state_slots,
            cont_op,
            step,
            limit_vreg,
            limit_const,
            matrix,
            const_inits,
        });
        break;
    }

    let Some(plan) = plan else {
        return false;
    };

    let k = plan.state_slots.len();
    let d = k + 2;
    let header_id = func.blocks[plan.header_idx].id;

    let fresh_vreg = |ty: IrType, func: &mut IrFunction| -> VReg {
        let r = VReg(func.vreg_types.len() as u32);
        func.vreg_types.push(ty);
        r
    };

    // Fast path: when the loop bound and all initial slot values are compile-time constants,
    // evaluate `M^steps * init_vec` in O(log N) wrapping i64 arithmetic at compile time.
    if let (Some(limit), Some(init_vec)) = (plan.limit_const, plan.const_inits.as_ref()) {
        let c0 = init_vec[k];
        let steps_opt: Option<u64> = match (plan.step, plan.cont_op) {
            (1, IrBinOp::Lt) => {
                if c0 < limit {
                    u64::try_from(limit as i128 - c0 as i128).ok()
                } else {
                    Some(0)
                }
            }
            (1, IrBinOp::Lte) => {
                if c0 <= limit {
                    u64::try_from(limit as i128 - c0 as i128 + 1).ok()
                } else {
                    Some(0)
                }
            }
            (1, IrBinOp::Neq) => {
                if c0 == limit {
                    Some(0)
                } else if c0 < limit {
                    u64::try_from(limit as i128 - c0 as i128).ok()
                } else {
                    None
                }
            }
            (-1, IrBinOp::Gt) => {
                if c0 > limit {
                    u64::try_from(c0 as i128 - limit as i128).ok()
                } else {
                    Some(0)
                }
            }
            (-1, IrBinOp::Gte) => {
                if c0 >= limit {
                    u64::try_from(c0 as i128 - limit as i128 + 1).ok()
                } else {
                    Some(0)
                }
            }
            (-1, IrBinOp::Neq) => {
                if c0 == limit {
                    Some(0)
                } else if c0 > limit {
                    u64::try_from(c0 as i128 - limit as i128).ok()
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(steps) = steps_opt
            && steps <= i64::MAX as u64
        {
            let mut full_mat = vec![vec![0i64; d]; d];
            for r in 0..k {
                full_mat[r] = plan.matrix[r].clone();
            }
            full_mat[k][k] = 1;
            full_mat[k][k + 1] = plan.step;
            full_mat[k + 1][k + 1] = 1;

            let mut vec = init_vec.clone();
            let mut rem = steps;
            while rem > 0 {
                if (rem & 1) != 0 {
                    let mut next = vec![0i64; d];
                    for r in 0..d {
                        let mut acc = 0i64;
                        for c in 0..d {
                            acc = acc.wrapping_add(full_mat[r][c].wrapping_mul(vec[c]));
                        }
                        next[r] = acc;
                    }
                    vec = next;
                }
                rem >>= 1;
                if rem > 0 {
                    let mut sq = vec![vec![0i64; d]; d];
                    for r in 0..d {
                        for c in 0..d {
                            let mut acc = 0i64;
                            for mid in 0..d {
                                acc = acc.wrapping_add(
                                    full_mat[r][mid].wrapping_mul(full_mat[mid][c]),
                                );
                            }
                            sq[r][c] = acc;
                        }
                    }
                    full_mat = sq;
                }
            }

            let mut stores = Vec::with_capacity((k + 1) * 2);
            for (idx, &slot) in plan.state_slots.iter().enumerate() {
                let rv = fresh_vreg(IrType::Int, func);
                stores.push(IrInst::ConstInt {
                    dst: rv,
                    value: vec[idx],
                });
                stores.push(IrInst::StoreSlot { slot, val: rv });
            }
            let cv = fresh_vreg(IrType::Int, func);
            stores.push(IrInst::ConstInt {
                dst: cv,
                value: vec[k],
            });
            stores.push(IrInst::StoreSlot {
                slot: plan.counter_slot,
                val: cv,
            });
            let pre = &mut func.blocks[plan.preheader_idx];
            pre.insts.extend(stores);
            pre.term = IrTerminator::Jump(plan.exit_bb);
            report.affine_loops_accelerated += 1;
            return true;
        }
    }
    let alloc_slot = |name: String, func: &mut IrFunction| -> SlotId {
        let s = SlotId(func.slots.len() as u32);
        func.slots.push((name, IrType::Int));
        s
    };

    let max_bid = func.blocks.iter().map(|b| b.id.0).max().unwrap_or(0);
    let init_id = BlockId(max_bid + 1);
    let loop_head_id = BlockId(max_bid + 2);
    let apply_id = BlockId(max_bid + 3);
    let sq_id = BlockId(max_bid + 4);

    let steps_slot = alloc_slot("__aff_steps".to_string(), func);
    let delta_slot = alloc_slot("__aff_delta".to_string(), func);
    let mut m_slots: Vec<Vec<SlotId>> = Vec::with_capacity(k);
    for r in 0..k {
        let mut row = Vec::with_capacity(d);
        for c in 0..d {
            row.push(alloc_slot(format!("__aff_m_{}_{}", r, c), func));
        }
        m_slots.push(row);
    }

    // Materialize limit_vreg in preheader if the constant lived inside header.
    let limit_vreg = if let Some(lv) = plan.limit_vreg {
        lv
    } else {
        let lv = fresh_vreg(IrType::Int, func);
        func.blocks[plan.preheader_idx].insts.push(IrInst::ConstInt {
            dst: lv,
            value: plan.limit_const.unwrap(),
        });
        lv
    };

    // Patch preheader: compute trip count `steps`; if range is non-empty and overflow-free
    // enter fast O(log N) path, otherwise fall back to original scalar `header_id`.
    let c0 = fresh_vreg(IrType::Int, func);
    let cmp0 = fresh_vreg(IrType::Bool, func);
    let diff = fresh_vreg(IrType::Int, func);
    let is_inclusive = matches!(plan.cont_op, IrBinOp::Lte | IrBinOp::Gte);
    let guard_cmp_op = match (plan.step, plan.cont_op) {
        (1, IrBinOp::Lte) => IrBinOp::Lte,
        (1, _) => IrBinOp::Lt,
        (-1, IrBinOp::Gte) => IrBinOp::Gte,
        _ => IrBinOp::Gt,
    };
    let (diff_lhs, diff_rhs) = if plan.step == 1 {
        (limit_vreg, c0)
    } else {
        (c0, limit_vreg)
    };

    let steps_val = if is_inclusive {
        let one = fresh_vreg(IrType::Int, func);
        let s = fresh_vreg(IrType::Int, func);
        let zero = fresh_vreg(IrType::Int, func);
        let diff_nonneg = fresh_vreg(IrType::Bool, func);
        let s_pos = fresh_vreg(IrType::Bool, func);
        let ok1 = fresh_vreg(IrType::Bool, func);
        let ok = fresh_vreg(IrType::Bool, func);
        let pre = &mut func.blocks[plan.preheader_idx];
        pre.insts.push(IrInst::LoadSlot {
            dst: c0,
            slot: plan.counter_slot,
        });
        pre.insts.push(IrInst::BinOp {
            dst: cmp0,
            op: guard_cmp_op,
            lhs: c0,
            rhs: limit_vreg,
        });
        pre.insts.push(IrInst::BinOp {
            dst: diff,
            op: IrBinOp::Sub,
            lhs: diff_lhs,
            rhs: diff_rhs,
        });
        pre.insts.push(IrInst::ConstInt { dst: one, value: 1 });
        pre.insts.push(IrInst::BinOp {
            dst: s,
            op: IrBinOp::Add,
            lhs: diff,
            rhs: one,
        });
        pre.insts.push(IrInst::ConstInt { dst: zero, value: 0 });
        pre.insts.push(IrInst::BinOp {
            dst: diff_nonneg,
            op: IrBinOp::Gte,
            lhs: diff,
            rhs: zero,
        });
        pre.insts.push(IrInst::BinOp {
            dst: s_pos,
            op: IrBinOp::Gt,
            lhs: s,
            rhs: zero,
        });
        pre.insts.push(IrInst::BinOp {
            dst: ok1,
            op: IrBinOp::And,
            lhs: cmp0,
            rhs: diff_nonneg,
        });
        pre.insts.push(IrInst::BinOp {
            dst: ok,
            op: IrBinOp::And,
            lhs: ok1,
            rhs: s_pos,
        });
        pre.term = IrTerminator::Branch {
            cond: ok,
            then_bb: init_id,
            else_bb: header_id,
        };
        s
    } else {
        let zero = fresh_vreg(IrType::Int, func);
        let s_pos = fresh_vreg(IrType::Bool, func);
        let ok = fresh_vreg(IrType::Bool, func);
        let pre = &mut func.blocks[plan.preheader_idx];
        pre.insts.push(IrInst::LoadSlot {
            dst: c0,
            slot: plan.counter_slot,
        });
        pre.insts.push(IrInst::BinOp {
            dst: cmp0,
            op: guard_cmp_op,
            lhs: c0,
            rhs: limit_vreg,
        });
        pre.insts.push(IrInst::BinOp {
            dst: diff,
            op: IrBinOp::Sub,
            lhs: diff_lhs,
            rhs: diff_rhs,
        });
        pre.insts.push(IrInst::ConstInt { dst: zero, value: 0 });
        pre.insts.push(IrInst::BinOp {
            dst: s_pos,
            op: IrBinOp::Gt,
            lhs: diff,
            rhs: zero,
        });
        pre.insts.push(IrInst::BinOp {
            dst: ok,
            op: IrBinOp::And,
            lhs: cmp0,
            rhs: s_pos,
        });
        pre.term = IrTerminator::Branch {
            cond: ok,
            then_bb: init_id,
            else_bb: header_id,
        };
        diff
    };

    // Block `init_id`: initialize `steps_slot`, `delta_slot = step`, and matrix slots `m_slots`.
    let mut init_insts = Vec::new();
    init_insts.push(IrInst::StoreSlot {
        slot: steps_slot,
        val: steps_val,
    });
    let step_v = fresh_vreg(IrType::Int, func);
    init_insts.push(IrInst::ConstInt {
        dst: step_v,
        value: plan.step,
    });
    init_insts.push(IrInst::StoreSlot {
        slot: delta_slot,
        val: step_v,
    });
    for r in 0..k {
        for c in 0..d {
            let cv = fresh_vreg(IrType::Int, func);
            init_insts.push(IrInst::ConstInt {
                dst: cv,
                value: plan.matrix[r][c],
            });
            init_insts.push(IrInst::StoreSlot {
                slot: m_slots[r][c],
                val: cv,
            });
        }
    }

    // Block `loop_head_id`: check `steps % 2 != 0`; if odd -> `apply_id`, else -> `sq_id`.
    let mut head_insts = Vec::new();
    let st_cur = fresh_vreg(IrType::Int, func);
    let two_v = fresh_vreg(IrType::Int, func);
    let rem_v = fresh_vreg(IrType::Int, func);
    let zero_v = fresh_vreg(IrType::Int, func);
    let is_odd = fresh_vreg(IrType::Bool, func);
    head_insts.push(IrInst::LoadSlot {
        dst: st_cur,
        slot: steps_slot,
    });
    head_insts.push(IrInst::ConstInt {
        dst: two_v,
        value: 2,
    });
    head_insts.push(IrInst::BinOp {
        dst: rem_v,
        op: IrBinOp::Mod,
        lhs: st_cur,
        rhs: two_v,
    });
    head_insts.push(IrInst::ConstInt {
        dst: zero_v,
        value: 0,
    });
    head_insts.push(IrInst::BinOp {
        dst: is_odd,
        op: IrBinOp::Neq,
        lhs: rem_v,
        rhs: zero_v,
    });

    // Block `apply_id`: apply M to `[state_0..state_{k-1}, counter, 1]`.
    let mut apply_insts = Vec::new();
    let mut old_s = Vec::with_capacity(k);
    for &s in &plan.state_slots {
        let v = fresh_vreg(IrType::Int, func);
        apply_insts.push(IrInst::LoadSlot { dst: v, slot: s });
        old_s.push(v);
    }
    let old_ctr = fresh_vreg(IrType::Int, func);
    apply_insts.push(IrInst::LoadSlot {
        dst: old_ctr,
        slot: plan.counter_slot,
    });
    let mut new_s = Vec::with_capacity(k);
    for r in 0..k {
        let mut acc = fresh_vreg(IrType::Int, func);
        apply_insts.push(IrInst::LoadSlot {
            dst: acc,
            slot: m_slots[r][k + 1],
        });
        for j in 0..k {
            let mij = fresh_vreg(IrType::Int, func);
            apply_insts.push(IrInst::LoadSlot {
                dst: mij,
                slot: m_slots[r][j],
            });
            let prod = fresh_vreg(IrType::Int, func);
            apply_insts.push(IrInst::BinOp {
                dst: prod,
                op: IrBinOp::Mul,
                lhs: mij,
                rhs: old_s[j],
            });
            let next = fresh_vreg(IrType::Int, func);
            apply_insts.push(IrInst::BinOp {
                dst: next,
                op: IrBinOp::Add,
                lhs: acc,
                rhs: prod,
            });
            acc = next;
        }
        let muk = fresh_vreg(IrType::Int, func);
        apply_insts.push(IrInst::LoadSlot {
            dst: muk,
            slot: m_slots[r][k],
        });
        let cprod = fresh_vreg(IrType::Int, func);
        apply_insts.push(IrInst::BinOp {
            dst: cprod,
            op: IrBinOp::Mul,
            lhs: muk,
            rhs: old_ctr,
        });
        let final_r = fresh_vreg(IrType::Int, func);
        apply_insts.push(IrInst::BinOp {
            dst: final_r,
            op: IrBinOp::Add,
            lhs: acc,
            rhs: cprod,
        });
        new_s.push(final_r);
    }
    for (r, &s) in plan.state_slots.iter().enumerate() {
        apply_insts.push(IrInst::StoreSlot {
            slot: s,
            val: new_s[r],
        });
    }
    let cur_delta = fresh_vreg(IrType::Int, func);
    apply_insts.push(IrInst::LoadSlot {
        dst: cur_delta,
        slot: delta_slot,
    });
    let next_ctr = fresh_vreg(IrType::Int, func);
    apply_insts.push(IrInst::BinOp {
        dst: next_ctr,
        op: IrBinOp::Add,
        lhs: old_ctr,
        rhs: cur_delta,
    });
    apply_insts.push(IrInst::StoreSlot {
        slot: plan.counter_slot,
        val: next_ctr,
    });

    // Block `sq_id`: `steps = steps / 2`; if `steps > 0`, square M and double `delta`, loop back.
    // Wait: check `steps / 2 > 0` first, or square before checking? Checking after halving saves
    // 1 redundant matrix squaring on the last bit; let's halve, check > 0, and put squaring in its own block!
    let sq_body_id = BlockId(max_bid + 5);
    let mut sq_check_insts = Vec::new();
    let st_now = fresh_vreg(IrType::Int, func);
    let two2 = fresh_vreg(IrType::Int, func);
    let half = fresh_vreg(IrType::Int, func);
    let zero2 = fresh_vreg(IrType::Int, func);
    let more = fresh_vreg(IrType::Bool, func);
    sq_check_insts.push(IrInst::LoadSlot {
        dst: st_now,
        slot: steps_slot,
    });
    sq_check_insts.push(IrInst::ConstInt {
        dst: two2,
        value: 2,
    });
    sq_check_insts.push(IrInst::BinOp {
        dst: half,
        op: IrBinOp::Div,
        lhs: st_now,
        rhs: two2,
    });
    sq_check_insts.push(IrInst::StoreSlot {
        slot: steps_slot,
        val: half,
    });
    sq_check_insts.push(IrInst::ConstInt {
        dst: zero2,
        value: 0,
    });
    sq_check_insts.push(IrInst::BinOp {
        dst: more,
        op: IrBinOp::Gt,
        lhs: half,
        rhs: zero2,
    });

    // Block `sq_body_id`: M = M * M, delta = delta + delta.
    let mut sq_insts = Vec::new();
    let mut old_m: Vec<Vec<VReg>> = Vec::with_capacity(k);
    for r in 0..k {
        let mut row = Vec::with_capacity(d);
        for c in 0..d {
            let v = fresh_vreg(IrType::Int, func);
            sq_insts.push(IrInst::LoadSlot {
                dst: v,
                slot: m_slots[r][c],
            });
            row.push(v);
        }
        old_m.push(row);
    }
    let old_d = fresh_vreg(IrType::Int, func);
    sq_insts.push(IrInst::LoadSlot {
        dst: old_d,
        slot: delta_slot,
    });
    let mut new_m: Vec<Vec<VReg>> = Vec::with_capacity(k);
    for r in 0..k {
        let mut row = Vec::with_capacity(d);
        for c in 0..d {
            let mut acc: Option<VReg> = None;
            for j in 0..k {
                let prod = fresh_vreg(IrType::Int, func);
                sq_insts.push(IrInst::BinOp {
                    dst: prod,
                    op: IrBinOp::Mul,
                    lhs: old_m[r][j],
                    rhs: old_m[j][c],
                });
                acc = Some(if let Some(prev) = acc {
                    let s = fresh_vreg(IrType::Int, func);
                    sq_insts.push(IrInst::BinOp {
                        dst: s,
                        op: IrBinOp::Add,
                        lhs: prev,
                        rhs: prod,
                    });
                    s
                } else {
                    prod
                });
            }
            let mut cell = acc.unwrap();
            if c == k {
                // + M[r][k] * 1
                let s = fresh_vreg(IrType::Int, func);
                sq_insts.push(IrInst::BinOp {
                    dst: s,
                    op: IrBinOp::Add,
                    lhs: cell,
                    rhs: old_m[r][k],
                });
                cell = s;
            } else if c == k + 1 {
                // + M[r][k] * delta + M[r][k+1]
                let ud = fresh_vreg(IrType::Int, func);
                sq_insts.push(IrInst::BinOp {
                    dst: ud,
                    op: IrBinOp::Mul,
                    lhs: old_m[r][k],
                    rhs: old_d,
                });
                let s1 = fresh_vreg(IrType::Int, func);
                sq_insts.push(IrInst::BinOp {
                    dst: s1,
                    op: IrBinOp::Add,
                    lhs: cell,
                    rhs: ud,
                });
                let s2 = fresh_vreg(IrType::Int, func);
                sq_insts.push(IrInst::BinOp {
                    dst: s2,
                    op: IrBinOp::Add,
                    lhs: s1,
                    rhs: old_m[r][k + 1],
                });
                cell = s2;
            }
            row.push(cell);
        }
        new_m.push(row);
    }
    for r in 0..k {
        for c in 0..d {
            sq_insts.push(IrInst::StoreSlot {
                slot: m_slots[r][c],
                val: new_m[r][c],
            });
        }
    }
    let next_d = fresh_vreg(IrType::Int, func);
    sq_insts.push(IrInst::BinOp {
        dst: next_d,
        op: IrBinOp::Add,
        lhs: old_d,
        rhs: old_d,
    });
    sq_insts.push(IrInst::StoreSlot {
        slot: delta_slot,
        val: next_d,
    });

    func.blocks.insert(
        plan.header_idx,
        IrBlock {
            id: sq_body_id,
            label: format!("affine_sq_{}", sq_body_id.0),
            insts: sq_insts,
            term: IrTerminator::Jump(loop_head_id),
        },
    );
    func.blocks.insert(
        plan.header_idx,
        IrBlock {
            id: sq_id,
            label: format!("affine_next_{}", sq_id.0),
            insts: sq_check_insts,
            term: IrTerminator::Branch {
                cond: more,
                then_bb: sq_body_id,
                else_bb: plan.exit_bb,
            },
        },
    );
    func.blocks.insert(
        plan.header_idx,
        IrBlock {
            id: apply_id,
            label: format!("affine_apply_{}", apply_id.0),
            insts: apply_insts,
            term: IrTerminator::Jump(sq_id),
        },
    );
    func.blocks.insert(
        plan.header_idx,
        IrBlock {
            id: loop_head_id,
            label: format!("affine_head_{}", loop_head_id.0),
            insts: head_insts,
            term: IrTerminator::Branch {
                cond: is_odd,
                then_bb: apply_id,
                else_bb: sq_id,
            },
        },
    );
    func.blocks.insert(
        plan.header_idx,
        IrBlock {
            id: init_id,
            label: format!("affine_init_{}", init_id.0),
            insts: init_insts,
            term: IrTerminator::Jump(loop_head_id),
        },
    );

    report.affine_loops_accelerated += 1;
    true
}

fn fresh_vreg(func: &mut IrFunction, ty: IrType) -> VReg {
    let r = VReg(func.vreg_types.len() as u32);
    func.vreg_types.push(ty);
    r
}

fn fresh_slot(func: &mut IrFunction, name: String, ty: IrType) -> SlotId {
    let s = SlotId(func.slots.len() as u32);
    func.slots.push((name, ty));
    s
}

fn compute_blocks_in_cycle(func: &IrFunction, indices: &HashMap<BlockId, usize>) -> Vec<bool> {
    let n = func.blocks.len();
    let mut in_cycle = vec![false; n];
    for start in 0..n {
        let mut visited = vec![false; n];
        let mut stack: Vec<usize> = successors(&func.blocks[start].term)
            .into_iter()
            .filter_map(|bb| indices.get(&bb).copied())
            .collect();
        while let Some(cur) = stack.pop() {
            if cur == start {
                in_cycle[start] = true;
                break;
            }
            if !visited[cur] {
                visited[cur] = true;
                for succ in successors(&func.blocks[cur].term) {
                    if let Some(&s_idx) = indices.get(&succ) {
                        stack.push(s_idx);
                    }
                }
            }
        }
    }
    in_cycle
}

fn emit_summary_init(
    func: &mut IrFunction,
    out: &mut Vec<IrInst>,
    elems: &[VReg],
    len_slot: Option<SlotId>,
    sum_slot: Option<(SlotId, bool)>,
) {
    if let Some(ls) = len_slot {
        let c = fresh_vreg(func, IrType::Int);
        out.push(IrInst::ConstInt {
            dst: c,
            value: elems.len() as i64,
        });
        out.push(IrInst::StoreSlot { slot: ls, val: c });
    }
    if let Some((ss, is_float)) = sum_slot {
        let ty = if is_float { IrType::Float } else { IrType::Int };
        if elems.is_empty() {
            let z = fresh_vreg(func, ty);
            if is_float {
                out.push(IrInst::ConstFloat {
                    dst: z,
                    bits: 0.0f64.to_bits(),
                });
            } else {
                out.push(IrInst::ConstInt { dst: z, value: 0 });
            }
            out.push(IrInst::StoreSlot { slot: ss, val: z });
        } else {
            let mut cur = if is_float {
                let z = fresh_vreg(func, IrType::Float);
                out.push(IrInst::ConstFloat {
                    dst: z,
                    bits: 0.0f64.to_bits(),
                });
                let first = fresh_vreg(func, IrType::Float);
                out.push(IrInst::BinOp {
                    dst: first,
                    op: IrBinOp::Add,
                    lhs: z,
                    rhs: elems[0],
                });
                first
            } else {
                elems[0]
            };
            for &e in &elems[1..] {
                let next = fresh_vreg(func, ty);
                out.push(IrInst::BinOp {
                    dst: next,
                    op: IrBinOp::Add,
                    lhs: cur,
                    rhs: e,
                });
                cur = next;
            }
            out.push(IrInst::StoreSlot { slot: ss, val: cur });
        }
    }
}

fn emit_summary_append(
    func: &mut IrFunction,
    out: &mut Vec<IrInst>,
    val: VReg,
    len_slot: Option<SlotId>,
    sum_slot: Option<(SlotId, bool)>,
) {
    if let Some(ls) = len_slot {
        let cur = fresh_vreg(func, IrType::Int);
        let one = fresh_vreg(func, IrType::Int);
        let next = fresh_vreg(func, IrType::Int);
        out.push(IrInst::LoadSlot { dst: cur, slot: ls });
        out.push(IrInst::ConstInt { dst: one, value: 1 });
        out.push(IrInst::BinOp {
            dst: next,
            op: IrBinOp::Add,
            lhs: cur,
            rhs: one,
        });
        out.push(IrInst::StoreSlot {
            slot: ls,
            val: next,
        });
    }
    if let Some((ss, is_float)) = sum_slot {
        let ty = if is_float { IrType::Float } else { IrType::Int };
        let cur = fresh_vreg(func, ty);
        let next = fresh_vreg(func, ty);
        out.push(IrInst::LoadSlot { dst: cur, slot: ss });
        out.push(IrInst::BinOp {
            dst: next,
            op: IrBinOp::Add,
            lhs: cur,
            rhs: val,
        });
        out.push(IrInst::StoreSlot {
            slot: ss,
            val: next,
        });
    }
}

/// Deforest non-escaping local lists whose only observations are `ListLen` and/or
/// `ListSum` (both wrapping integer and strict left-to-right IEEE-754 float, plus
/// `ListAppend`), and fuse single-use `ListSum(ListTake(xs, count))` pipelines into
/// zero-allocation `ListWeightedSum` reductions.
fn deforest_summary_lists(func: &mut IrFunction, report: &mut OptimizationReport) {
    deforest_take_sum(func, report);
    for _ in 0..8 {
        let changed = deforest_summary_lists_single_alloc(func, report)
            || deforest_summary_lists_reassigned_slot(func, report);
        if !changed {
            break;
        }
    }
}

fn deforest_summary_lists_single_alloc(
    func: &mut IrFunction,
    report: &mut OptimizationReport,
) -> bool {
    let n = func.blocks.len();
    if n == 0 {
        return false;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return false;
    }
    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);
    let in_cycle = compute_blocks_in_cycle(func, &indices);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_pos: HashMap<VReg, Option<(usize, usize)>> = HashMap::new();
    let mut slot_store_counts: HashMap<SlotId, usize> = HashMap::new();
    let mut slot_loads: HashMap<SlotId, Vec<(usize, usize)>> = HashMap::new();
    let mut lists: HashMap<VReg, (usize, usize, Vec<VReg>)> = HashMap::new();

    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_pos.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (i_idx, inst) in block.insts.iter().enumerate() {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_pos.insert(dst, Some((b_idx, i_idx)));
            }
            match inst {
                IrInst::ListNew { dst, elems } => {
                    lists.insert(*dst, (b_idx, i_idx, elems.clone()));
                }
                IrInst::StoreSlot { slot, .. } => {
                    *slot_store_counts.entry(*slot).or_insert(0) += 1;
                }
                IrInst::LoadSlot { slot, .. } => {
                    slot_loads.entry(*slot).or_default().push((b_idx, i_idx));
                }
                _ => {}
            }
        }
    }
    if lists.is_empty() {
        return false;
    }

    let dominates_pos = |pos: Option<(usize, usize)>, use_b: usize, use_i: usize| -> bool {
        match pos {
            None => true,
            Some((db, di)) => {
                if db == use_b {
                    di < use_i
                } else {
                    dom[use_b][db]
                }
            }
        }
    };

    let mut escaping: HashSet<VReg> = HashSet::new();
    for (&dst, (db, di, elems)) in &lists {
        if def_counts.get(&dst) != Some(&1) {
            escaping.insert(dst);
            continue;
        }
        if elems.iter().any(|e| {
            def_counts.get(e) != Some(&1)
                || !def_pos
                    .get(e)
                    .is_some_and(|p| dominates_pos(*p, *db, *di))
        }) {
            escaping.insert(dst);
        }
    }

    let mut vreg_origin: HashMap<VReg, VReg> = lists
        .keys()
        .filter(|d| !escaping.contains(*d))
        .map(|&d| (d, d))
        .collect();
    let mut slot_origin: HashMap<SlotId, VReg> = HashMap::new();

    loop {
        let mut changed = false;
        for (b_idx, block) in func.blocks.iter().enumerate() {
            for (i_idx, inst) in block.insts.iter().enumerate() {
                match *inst {
                    IrInst::Copy { dst, src } => {
                        if let Some(&root) = vreg_origin.get(&src) {
                            if def_counts.get(&dst) == Some(&1) {
                                if vreg_origin.insert(dst, root) != Some(root) {
                                    changed = true;
                                }
                            } else {
                                escaping.insert(root);
                            }
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        if let Some(&root) = vreg_origin.get(&val) {
                            let single_dom_store = slot_store_counts.get(&slot) == Some(&1)
                                && slot_loads.get(&slot).is_none_or(|loads| {
                                    loads.iter().all(|&(lb, li)| {
                                        dominates_pos(Some((b_idx, i_idx)), lb, li)
                                    })
                                });
                            if single_dom_store {
                                if let Some(prev) = slot_origin.insert(slot, root) {
                                    if prev != root {
                                        escaping.insert(prev);
                                        escaping.insert(root);
                                    }
                                } else {
                                    changed = true;
                                }
                            } else {
                                escaping.insert(root);
                            }
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if let Some(&root) = slot_origin.get(&slot) {
                            if def_counts.get(&dst) == Some(&1) {
                                if vreg_origin.insert(dst, root) != Some(root) {
                                    changed = true;
                                }
                            } else {
                                escaping.insert(root);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut has_append: HashSet<VReg> = HashSet::new();
    let mut uses_len: HashSet<VReg> = HashSet::new();
    let mut sum_kind: HashMap<VReg, bool> = HashMap::new();
    let mut non_int_append: HashSet<VReg> = HashSet::new();
    let mut non_float_append: HashSet<VReg> = HashSet::new();

    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (i_idx, inst) in block.insts.iter().enumerate() {
            let check_cycle_bound = |root: VReg, esc: &mut HashSet<VReg>| {
                let (db, di, _) = lists[&root];
                if in_cycle[db] && (b_idx != db || i_idx <= di) {
                    esc.insert(root);
                }
            };
            match inst {
                IrInst::ListNew { dst, elems } => {
                    for e in elems {
                        if let Some(&root) = vreg_origin.get(e) {
                            escaping.insert(root);
                        }
                    }
                    let _ = dst;
                }
                IrInst::Copy { src, .. } => {
                    if let Some(&root) = vreg_origin.get(src) {
                        check_cycle_bound(root, &mut escaping);
                    }
                }
                IrInst::StoreSlot { slot, val } => {
                    if let Some(&root) = vreg_origin.get(val) {
                        if slot_origin.get(slot) != Some(&root) {
                            escaping.insert(root);
                        } else {
                            check_cycle_bound(root, &mut escaping);
                        }
                    }
                }
                IrInst::LoadSlot { slot, .. } => {
                    if let Some(&root) = slot_origin.get(slot) {
                        check_cycle_bound(root, &mut escaping);
                    }
                }
                IrInst::ListAppend { list, val } => {
                    if let Some(&vroot) = vreg_origin.get(val) {
                        escaping.insert(vroot);
                        if let Some(&lroot) = vreg_origin.get(list) {
                            escaping.insert(lroot);
                        }
                    } else if let Some(&root) = vreg_origin.get(list) {
                        check_cycle_bound(root, &mut escaping);
                        has_append.insert(root);
                        let vty = func.vreg_types.get(val.0 as usize).copied();
                        if vty != Some(IrType::Int) {
                            non_int_append.insert(root);
                        }
                        if vty != Some(IrType::Float) {
                            non_float_append.insert(root);
                        }
                    }
                }
                IrInst::ListLen { list, .. } => {
                    if let Some(&root) = vreg_origin.get(list) {
                        check_cycle_bound(root, &mut escaping);
                        uses_len.insert(root);
                    }
                }
                IrInst::ListSum {
                    list, is_float, ..
                } => {
                    if let Some(&root) = vreg_origin.get(list) {
                        check_cycle_bound(root, &mut escaping);
                        if let Some(&prev) = sum_kind.get(&root) {
                            if prev != *is_float {
                                escaping.insert(root);
                            }
                        } else {
                            sum_kind.insert(root, *is_float);
                        }
                    }
                }
                _ => {
                    for op in inst_operands_readonly(inst) {
                        if let Some(&root) = vreg_origin.get(&op) {
                            escaping.insert(root);
                        }
                    }
                }
            }
        }
        match block.term {
            IrTerminator::Branch { cond, .. } => {
                if let Some(&root) = vreg_origin.get(&cond) {
                    escaping.insert(root);
                }
            }
            IrTerminator::Return(Some(r)) => {
                if let Some(&root) = vreg_origin.get(&r) {
                    escaping.insert(root);
                }
            }
            _ => {}
        }
    }

    lists.retain(|root, (_, _, elems)| {
        if escaping.contains(root) {
            return false;
        }
        if !has_append.contains(root) && !sum_kind.contains_key(root) {
            return false;
        }
        if let Some(&is_float) = sum_kind.get(root) {
            let expected_ty = if is_float { IrType::Float } else { IrType::Int };
            let bad_append = if is_float {
                non_float_append.contains(root)
            } else {
                non_int_append.contains(root)
            };
            if bad_append
                || elems
                    .iter()
                    .any(|e| func.vreg_types.get(e.0 as usize) != Some(&expected_ty))
            {
                return false;
            }
        }
        true
    });

    if lists.is_empty() {
        return false;
    }

    let mut summary_slots: HashMap<VReg, (Option<SlotId>, Option<(SlotId, bool)>)> = HashMap::new();
    let mut roots_sorted: Vec<VReg> = lists.keys().copied().collect();
    roots_sorted.sort_by_key(|r| r.0);
    for root in roots_sorted {
        let ls = uses_len
            .contains(&root)
            .then(|| fresh_slot(func, format!("__list_len_{}", root.0), IrType::Int));
        let ss = sum_kind.get(&root).map(|&is_float| {
            let ty = if is_float { IrType::Float } else { IrType::Int };
            (
                fresh_slot(func, format!("__list_sum_{}", root.0), ty),
                is_float,
            )
        });
        summary_slots.insert(root, (ls, ss));
    }

    let block_count = func.blocks.len();
    for bi in 0..block_count {
        let old_insts = std::mem::take(&mut func.blocks[bi].insts);
        let mut new_insts = Vec::with_capacity(old_insts.len());
        for inst in old_insts {
            match inst {
                IrInst::ListNew { dst, ref elems } if lists.contains_key(&dst) => {
                    let (ls, ss) = summary_slots[&dst];
                    emit_summary_init(func, &mut new_insts, elems, ls, ss);
                }
                IrInst::StoreSlot { slot, .. }
                    if slot_origin
                        .get(&slot)
                        .is_some_and(|r| lists.contains_key(r)) => {}
                IrInst::LoadSlot { slot, .. }
                    if slot_origin
                        .get(&slot)
                        .is_some_and(|r| lists.contains_key(r)) => {}
                IrInst::Copy { dst, .. }
                    if vreg_origin
                        .get(&dst)
                        .is_some_and(|r| lists.contains_key(r)) => {}
                IrInst::ListAppend { list, val }
                    if vreg_origin
                        .get(&list)
                        .is_some_and(|r| lists.contains_key(r)) =>
                {
                    let root = vreg_origin[&list];
                    let (ls, ss) = summary_slots[&root];
                    emit_summary_append(func, &mut new_insts, val, ls, ss);
                }
                IrInst::ListLen { dst, list }
                    if vreg_origin
                        .get(&list)
                        .is_some_and(|r| lists.contains_key(r)) =>
                {
                    let root = vreg_origin[&list];
                    let ls = summary_slots[&root].0.unwrap();
                    new_insts.push(IrInst::LoadSlot { dst, slot: ls });
                }
                IrInst::ListSum { dst, list, .. }
                    if vreg_origin
                        .get(&list)
                        .is_some_and(|r| lists.contains_key(r)) =>
                {
                    let root = vreg_origin[&list];
                    let (ss, _) = summary_slots[&root].1.unwrap();
                    new_insts.push(IrInst::LoadSlot { dst, slot: ss });
                }
                other => new_insts.push(other),
            }
        }
        func.blocks[bi].insts = new_insts;
    }

    report.summary_lists_deforested += lists.len();
    true
}

/// Deforest a reassigned single-owning list slot (e.g. `set xs to []` inside a loop),
/// resetting `(len_slot, sum_slot)` at each `StoreSlot` and rejecting any loaded pointer
/// used across a reassignment or escaping the block.
fn deforest_summary_lists_reassigned_slot(
    func: &mut IrFunction,
    report: &mut OptimizationReport,
) -> bool {
    let n = func.blocks.len();
    if n == 0 {
        return false;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return false;
    }
    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut use_counts: HashMap<VReg, usize> = HashMap::new();
    let mut list_news: HashMap<VReg, (usize, usize, Vec<VReg>)> = HashMap::new();
    let mut slot_stores: HashMap<SlotId, Vec<(usize, usize, VReg)>> = HashMap::new();
    let mut slot_loads: HashMap<SlotId, Vec<(usize, usize, VReg)>> = HashMap::new();

    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (i_idx, inst) in block.insts.iter().enumerate() {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
            }
            for op in inst_operands_readonly(inst) {
                *use_counts.entry(op).or_insert(0) += 1;
            }
            match inst {
                IrInst::ListNew { dst, elems } => {
                    list_news.insert(*dst, (b_idx, i_idx, elems.clone()));
                }
                IrInst::StoreSlot { slot, val } => {
                    slot_stores.entry(*slot).or_default().push((b_idx, i_idx, *val));
                }
                IrInst::LoadSlot { dst, slot } => {
                    slot_loads.entry(*slot).or_default().push((b_idx, i_idx, *dst));
                }
                _ => {}
            }
        }
        match block.term {
            IrTerminator::Branch { cond, .. } => {
                *use_counts.entry(cond).or_insert(0) += 1;
            }
            IrTerminator::Return(Some(r)) => {
                *use_counts.entry(r).or_insert(0) += 1;
            }
            _ => {}
        }
    }

    let mut chosen: Option<(
        SlotId,
        HashSet<VReg>,              // ListNew VRegs to remove
        HashMap<(usize, usize), Vec<VReg>>, // StoreSlot pos -> ListNew elems
        HashSet<VReg>,              // tracked load/copy VRegs
        bool,                       // uses_len
        bool,                       // uses_sum
    )> = None;

    for (s_idx, (_, ty)) in func.slots.iter().enumerate() {
        if *ty != IrType::Ptr {
            continue;
        }
        let slot = SlotId(s_idx as u32);
        let Some(stores) = slot_stores.get(&slot) else {
            continue;
        };
        if stores.is_empty() {
            continue;
        }
        let mut store_blocks: HashSet<usize> = HashSet::new();
        let mut store_by_block: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut removed_news: HashSet<VReg> = HashSet::new();
        let mut store_elems: HashMap<(usize, usize), Vec<VReg>> = HashMap::new();
        let mut stores_ok = true;
        for &(sb, si, val) in stores {
            let Some((lb, li, elems)) = list_news.get(&val) else {
                stores_ok = false;
                break;
            };
            if *lb != sb
                || *li >= si
                || def_counts.get(&val) != Some(&1)
                || use_counts.get(&val) != Some(&1)
            {
                stores_ok = false;
                break;
            }
            store_blocks.insert(sb);
            store_by_block.entry(sb).or_default().push(si);
            removed_news.insert(val);
            store_elems.insert((sb, si), elems.clone());
        }
        if !stores_ok {
            continue;
        }

        // Every load of `slot` must be dominated by at least one `StoreSlot(slot)`.
        let empty_loads = Vec::new();
        let loads = slot_loads.get(&slot).unwrap_or(&empty_loads);
        let loads_dominated = loads.iter().all(|&(lb, li, _)| {
            let earlier_in_block = store_by_block
                .get(&lb)
                .is_some_and(|sis| sis.iter().any(|&si| si < li));
            earlier_in_block || store_blocks.iter().any(|&sb| sb != lb && dom[lb][sb])
        });
        if !loads_dominated {
            continue;
        }

        // Track every loaded pointer and same-block Copy chain back to its LoadSlot position.
        let mut tracked: HashMap<VReg, (usize, usize)> = HashMap::new();
        let mut ok = true;
        for &(lb, li, dst) in loads {
            if def_counts.get(&dst) != Some(&1) {
                ok = false;
                break;
            }
            tracked.insert(dst, (lb, li));
        }
        if !ok {
            continue;
        }
        loop {
            let mut added = false;
            for (b_idx, block) in func.blocks.iter().enumerate() {
                for (i_idx, inst) in block.insts.iter().enumerate() {
                    if let IrInst::Copy { dst, src } = *inst
                        && let Some(&(lb, li)) = tracked.get(&src)
                    {
                        if lb != b_idx
                            || i_idx <= li
                            || def_counts.get(&dst) != Some(&1)
                            || store_by_block
                                .get(&b_idx)
                                .is_some_and(|sis| sis.iter().any(|&si| li < si && si < i_idx))
                        {
                            ok = false;
                            break;
                        }
                        if !tracked.contains_key(&dst) {
                            tracked.insert(dst, (lb, li));
                            added = true;
                        }
                    }
                }
                if !ok {
                    break;
                }
            }
            if !ok || !added {
                break;
            }
        }
        if !ok {
            continue;
        }

        let mut has_append = false;
        let mut uses_len = false;
        let mut uses_sum = false;
        let mut non_int_append = false;

        'check_uses: for (b_idx, block) in func.blocks.iter().enumerate() {
            for (i_idx, inst) in block.insts.iter().enumerate() {
                let valid_use = |v: VReg| -> bool {
                    let Some(&(lb, li)) = tracked.get(&v) else {
                        return false;
                    };
                    lb == b_idx
                        && i_idx > li
                        && !store_by_block
                            .get(&b_idx)
                            .is_some_and(|sis| sis.iter().any(|&si| li < si && si < i_idx))
                };
                match inst {
                    IrInst::Copy { src, .. } if tracked.contains_key(src) => {
                        if !valid_use(*src) {
                            ok = false;
                            break 'check_uses;
                        }
                    }
                    IrInst::ListAppend { list, val } => {
                        if tracked.contains_key(val) {
                            ok = false;
                            break 'check_uses;
                        }
                        if tracked.contains_key(list) {
                            if !valid_use(*list) {
                                ok = false;
                                break 'check_uses;
                            }
                            has_append = true;
                            if func.vreg_types.get(val.0 as usize) != Some(&IrType::Int) {
                                non_int_append = true;
                            }
                        }
                    }
                    IrInst::ListLen { list, .. } if tracked.contains_key(list) => {
                        if !valid_use(*list) {
                            ok = false;
                            break 'check_uses;
                        }
                        uses_len = true;
                    }
                    IrInst::ListSum {
                        list, is_float, ..
                    } if tracked.contains_key(list) => {
                        if *is_float || !valid_use(*list) {
                            ok = false;
                            break 'check_uses;
                        }
                        uses_sum = true;
                    }
                    _ => {
                        for op in inst_operands_readonly(inst) {
                            if tracked.contains_key(&op) {
                                ok = false;
                                break 'check_uses;
                            }
                        }
                    }
                }
            }
            match block.term {
                IrTerminator::Branch { cond, .. } if tracked.contains_key(&cond) => {
                    ok = false;
                    break 'check_uses;
                }
                IrTerminator::Return(Some(r)) if tracked.contains_key(&r) => {
                    ok = false;
                    break 'check_uses;
                }
                _ => {}
            }
        }
        if !ok || (!has_append && !uses_sum) {
            continue;
        }
        if uses_sum
            && (non_int_append
                || store_elems.values().any(|elems| {
                    elems
                        .iter()
                        .any(|e| func.vreg_types.get(e.0 as usize) != Some(&IrType::Int))
                }))
        {
            continue;
        }

        chosen = Some((
            slot,
            removed_news,
            store_elems,
            tracked.into_keys().collect(),
            uses_len,
            uses_sum,
        ));
        break;
    }

    let Some((slot, removed_news, store_elems, tracked_vregs, uses_len, uses_sum)) = chosen else {
        return false;
    };

    let len_slot =
        uses_len.then(|| fresh_slot(func, format!("__slot_list_len_{}", slot.0), IrType::Int));
    let sum_slot = uses_sum.then(|| {
        (
            fresh_slot(func, format!("__slot_list_sum_{}", slot.0), IrType::Int),
            false,
        )
    });

    let block_count = func.blocks.len();
    for bi in 0..block_count {
        let old_insts = std::mem::take(&mut func.blocks[bi].insts);
        let mut new_insts = Vec::with_capacity(old_insts.len());
        for (ii, inst) in old_insts.into_iter().enumerate() {
            match inst {
                IrInst::ListNew { dst, .. } if removed_news.contains(&dst) => {}
                IrInst::StoreSlot { slot: s, .. } if s == slot => {
                    let elems = &store_elems[&(bi, ii)];
                    emit_summary_init(func, &mut new_insts, elems, len_slot, sum_slot);
                }
                IrInst::LoadSlot { slot: s, .. } if s == slot => {}
                IrInst::Copy { dst, .. } if tracked_vregs.contains(&dst) => {}
                IrInst::ListAppend { list, val } if tracked_vregs.contains(&list) => {
                    emit_summary_append(func, &mut new_insts, val, len_slot, sum_slot);
                }
                IrInst::ListLen { dst, list } if tracked_vregs.contains(&list) => {
                    new_insts.push(IrInst::LoadSlot {
                        dst,
                        slot: len_slot.unwrap(),
                    });
                }
                IrInst::ListSum {
                    dst,
                    list,
                    is_float: false,
                    ..
                } if tracked_vregs.contains(&list) => {
                    new_insts.push(IrInst::LoadSlot {
                        dst,
                        slot: sum_slot.unwrap().0,
                    });
                }
                other => new_insts.push(other),
            }
        }
        func.blocks[bi].insts = new_insts;
    }

    report.summary_lists_deforested += 1;
    true
}

/// Fuses single-use `ListSum { is_float: false }(ListTake(xs, count))` in the same block
/// (with no intervening mutation of `xs`) into a zero-allocation `ListWeightedSum([(xs, 1)], count)`.
fn deforest_take_sum(func: &mut IrFunction, report: &mut OptimizationReport) {
    let mut use_counts: HashMap<VReg, usize> = HashMap::new();
    for blk in &func.blocks {
        for inst in &blk.insts {
            for op in inst_operands_readonly(inst) {
                *use_counts.entry(op).or_insert(0) += 1;
            }
        }
        if let IrTerminator::Branch { cond, .. } | IrTerminator::Return(Some(cond)) = blk.term {
            *use_counts.entry(cond).or_insert(0) += 1;
        }
    }
    for blk in &mut func.blocks {
        let mut takes: HashMap<VReg, (usize, VReg, VReg)> = HashMap::new();
        let mut to_nop: Vec<usize> = Vec::new();
        for i in 0..blk.insts.len() {
            match blk.insts[i] {
                IrInst::ListTake { dst, list, count } => {
                    if use_counts.get(&dst) == Some(&1) {
                        takes.insert(dst, (i, list, count));
                    }
                }
                IrInst::ListAppend { .. }
                | IrInst::ListSet { .. }
                | IrInst::Call { .. }
                | IrInst::CallCap { .. }
                | IrInst::CCall { .. }
                | IrInst::CMemWrite { .. }
                | IrInst::HostStdCall { .. } => {
                    takes.clear();
                }
                IrInst::ListSum {
                    dst,
                    list,
                    is_float: false,
                    ..
                } => {
                    if let Some((take_idx, src_list, count)) = takes.remove(&list) {
                        blk.insts[i] = IrInst::ListWeightedSum {
                            dst,
                            terms: vec![(src_list, 1)],
                            len: count,
                        };
                        to_nop.push(take_idx);
                        report.summary_lists_deforested += 1;
                    }
                }
                _ => {}
            }
        }
        for idx in to_nop {
            blk.insts[idx] = IrInst::Nop;
        }
    }
}

struct AutonomousLoopPlan {
    preheader_idx: usize,
    header_idx: usize,
    body_indices: Vec<usize>, // topological order: [body_entry_idx, ..., latch_idx]
    header_id: BlockId,
    latch_id: BlockId,
    exit_bb: BlockId,
    counter_slot: SlotId,
    limit_vreg: Option<VReg>,
    limit_const: Option<i64>,
    state_slots: Vec<SlotId>,
    int_acc_slots: Vec<SlotId>,
    float_acc_slot: Option<SlotId>,
    float_terms: Vec<(VReg, bool)>,
}

fn analyze_autonomous_cycle_loop(
    func: &IrFunction,
    seen_headers: &HashSet<BlockId>,
    want_float_acc: bool,
) -> Option<AutonomousLoopPlan> {
    let n = func.blocks.len();
    if n < 3 {
        return None;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return None;
    }
    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_block.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_block.insert(dst, Some(b_idx));
            }
            if let IrInst::ConstInt { dst, value } = *inst {
                const_ints.insert(dst, value);
            }
        }
    }
    const_ints.retain(|r, _| def_counts.get(r) == Some(&1));

    'search: for (header_idx, header) in func.blocks.iter().enumerate() {
        if seen_headers.contains(&header.id) {
            continue;
        }
        let IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        } = header.term
        else {
            continue;
        };

        if preds[header_idx].len() != 2 {
            continue;
        }
        let p0 = preds[header_idx][0];
        let p1 = preds[header_idx][1];
        let (preheader_idx, latch_idx) = if dom[p0][header_idx] && !dom[p1][header_idx] {
            (p1, p0)
        } else if dom[p1][header_idx] && !dom[p0][header_idx] {
            (p0, p1)
        } else {
            continue;
        };
        if func.blocks[preheader_idx].term != IrTerminator::Jump(header.id)
            || func.blocks[latch_idx].term != IrTerminator::Jump(header.id)
        {
            continue;
        }
        if !dom[preheader_idx][indices[&BlockId(0)]] || !dom[latch_idx][header_idx] {
            continue;
        }

        // Identify which branch arm enters the acyclic body subgraph terminating at `latch_idx`.
        let collect_body = |entry_bb: BlockId| -> Option<Vec<usize>> {
            let &entry_idx = indices.get(&entry_bb)?;
            if entry_idx == header_idx || !dom[entry_idx][header_idx] {
                return None;
            }
            let mut visited: HashSet<usize> = HashSet::new();
            let mut stack = vec![entry_idx];
            while let Some(bi) = stack.pop() {
                if !visited.insert(bi) {
                    continue;
                }
                if visited.len() > 12 {
                    return None;
                }
                if bi == latch_idx {
                    continue;
                }
                let succs: Vec<BlockId> = successors(&func.blocks[bi].term).collect();
                if succs.is_empty() {
                    return None;
                }
                for s in succs {
                    if s == header.id {
                        return None; // extra backedge
                    }
                    let &si = indices.get(&s)?;
                    if !dom[si][header_idx] {
                        return None; // early exit
                    }
                    stack.push(si);
                }
            }
            if !visited.contains(&latch_idx) {
                return None;
            }
            // Verify closed entry (no side-entry from outside `{header_idx} U visited`).
            for &bi in &visited {
                for &p in &preds[bi] {
                    if p != header_idx && !visited.contains(&p) {
                        return None;
                    }
                }
            }
            // Topological sort of `visited` (rejects inner cycles).
            let mut indeg: HashMap<usize, usize> = visited.iter().map(|&b| (b, 0)).collect();
            let mut adj: HashMap<usize, Vec<usize>> = HashMap::new();
            for &bi in &visited {
                if bi == latch_idx {
                    continue;
                }
                for s in successors(&func.blocks[bi].term) {
                    let si = indices[&s];
                    if visited.contains(&si) {
                        adj.entry(bi).or_default().push(si);
                        *indeg.get_mut(&si).unwrap() += 1;
                    }
                }
            }
            let mut ready: Vec<usize> = indeg
                .iter()
                .filter_map(|(&b, &d)| (d == 0).then_some(b))
                .collect();
            ready.sort_unstable();
            let mut topo = Vec::with_capacity(visited.len());
            while let Some(u) = ready.pop() {
                topo.push(u);
                if let Some(nexts) = adj.get(&u) {
                    for &v in nexts {
                        let d = indeg.get_mut(&v).unwrap();
                        *d -= 1;
                        if *d == 0 {
                            ready.push(v);
                        }
                    }
                }
            }
            if topo.len() != visited.len()
                || topo.first() != Some(&entry_idx)
                || topo.last() != Some(&latch_idx)
            {
                return None;
            }
            Some(topo)
        };

        let (body_indices, exit_bb, inverted) = if let Some(topo) = collect_body(then_bb) {
            if indices.get(&else_bb).is_some_and(|e| topo.contains(e)) {
                continue;
            }
            (topo, else_bb, false)
        } else if let Some(topo) = collect_body(else_bb) {
            if indices.get(&then_bb).is_some_and(|e| topo.contains(e)) {
                continue;
            }
            (topo, then_bb, true)
        } else {
            continue;
        };

        let live_header: Vec<&IrInst> = header
            .insts
            .iter()
            .filter(|i| !matches!(i, IrInst::Nop))
            .collect();
        let (counter_slot, raw_op, limit_vreg, limit_const) = match live_header.as_slice() {
            [
                IrInst::LoadSlot {
                    dst: i_reg,
                    slot: c_slot,
                },
                IrInst::BinOp {
                    dst: test,
                    op,
                    lhs,
                    rhs,
                },
            ] if *test == cond && !is_float_inst(&func.vreg_types, live_header[1]) => {
                let (norm_op, lim_r) = if *lhs == *i_reg {
                    (*op, *rhs)
                } else if *rhs == *i_reg {
                    let Some(flipped) = flip_cmp_op(*op) else {
                        continue;
                    };
                    (flipped, *lhs)
                } else {
                    continue;
                };
                let inv = def_counts.get(&lim_r) == Some(&1)
                    && match def_block.get(&lim_r) {
                        Some(None) => true,
                        Some(Some(db)) => dom[preheader_idx][*db],
                        None => false,
                    };
                if !inv {
                    continue;
                }
                (*c_slot, norm_op, Some(lim_r), const_ints.get(&lim_r).copied())
            }
            [
                IrInst::LoadSlot {
                    dst: i_reg,
                    slot: c_slot,
                },
                IrInst::ConstInt {
                    dst: c_dst,
                    value: c_val,
                },
                IrInst::BinOp {
                    dst: test,
                    op,
                    lhs,
                    rhs,
                },
            ] if *test == cond && !is_float_inst(&func.vreg_types, live_header[2]) => {
                let norm_op = if *lhs == *i_reg && *rhs == *c_dst {
                    *op
                } else if *rhs == *i_reg && *lhs == *c_dst {
                    let Some(flipped) = flip_cmp_op(*op) else {
                        continue;
                    };
                    flipped
                } else {
                    continue;
                };
                (*c_slot, norm_op, None, Some(*c_val))
            }
            _ => continue,
        };

        let cont_op = if inverted {
            negate_cmp_op(raw_op)
        } else {
            Some(raw_op)
        };
        // Strict `<` only: rejects `<=` so `i <= i64::MAX` infinite-loop semantics stay exact.
        if cont_op != Some(IrBinOp::Lt) {
            continue;
        }
        if func.slots.get(counter_slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
            continue;
        }
        if let Some(lv) = limit_vreg
            && func.vreg_types.get(lv.0 as usize) != Some(&IrType::Int)
        {
            continue;
        }

        // Preserve small constant-trip loops untouched (keeps static step-budget proofs intact
        // and avoids Brent probe overhead on tiny loops).
        if let Some(lim_c) = limit_const {
            let mut init_c = None;
            for inst in func.blocks[preheader_idx].insts.iter().rev() {
                if let IrInst::StoreSlot { slot, val } = *inst
                    && slot == counter_slot
                {
                    init_c = const_ints.get(&val).copied();
                    break;
                }
            }
            if let Some(ic) = init_c
                && (lim_c as i128 - ic as i128) <= 1024
            {
                continue;
            }
        }

        let total_insts: usize = body_indices
            .iter()
            .map(|&bi| func.blocks[bi].insts.len())
            .sum();
        if total_insts == 0 || total_insts > 80 {
            continue;
        }
        let body_set: HashSet<usize> = body_indices.iter().copied().collect();

        // Reject if any VReg defined in `header` or `body_indices` is used outside the loop.
        let mut loop_defs: HashSet<VReg> = HashSet::new();
        for inst in &header.insts {
            if let Some(d) = inst.dst() {
                loop_defs.insert(d);
            }
        }
        for &bi in &body_indices {
            for inst in &func.blocks[bi].insts {
                if let Some(d) = inst.dst() {
                    loop_defs.insert(d);
                }
            }
        }
        let escapes = func.blocks.iter().enumerate().any(|(bi, blk)| {
            if bi == header_idx || body_set.contains(&bi) {
                return false;
            }
            blk.insts
                .iter()
                .any(|inst| inst_operands_readonly(inst).iter().any(|r| loop_defs.contains(r)))
                || match blk.term {
                    IrTerminator::Branch { cond, .. } => loop_defs.contains(&cond),
                    IrTerminator::Return(Some(r)) => loop_defs.contains(&r),
                    _ => false,
                }
        });
        if escapes {
            continue;
        }

        // Exact multi-block must-written / read-before-write analysis across `body_indices`.
        let mut written_slots: BTreeSet<SlotId> = BTreeSet::new();
        let mut read_before_write: BTreeSet<SlotId> = BTreeSet::new();
        let mut must_written_out: HashMap<usize, BTreeSet<SlotId>> = HashMap::new();
        for &bi in &body_indices {
            let mut cur_written: BTreeSet<SlotId> = if bi == body_indices[0] {
                BTreeSet::new()
            } else {
                let mut iter = preds[bi]
                    .iter()
                    .copied()
                    .filter(|p| body_set.contains(p));
                let Some(first_p) = iter.next() else {
                    continue 'search;
                };
                let mut inter = must_written_out[&first_p].clone();
                for p in iter {
                    let po = &must_written_out[&p];
                    inter.retain(|s| po.contains(s));
                }
                inter
            };
            for inst in &func.blocks[bi].insts {
                match *inst {
                    IrInst::LoadSlot { slot, .. } => {
                        if !cur_written.contains(&slot) {
                            read_before_write.insert(slot);
                        }
                    }
                    IrInst::StoreSlot { slot, .. } => {
                        written_slots.insert(slot);
                        cur_written.insert(slot);
                    }
                    IrInst::Nop
                    | IrInst::ConstInt { .. }
                    | IrInst::ConstFloat { .. }
                    | IrInst::ConstBool { .. }
                    | IrInst::Copy { .. }
                    | IrInst::BitcastFloatToInt { .. }
                    | IrInst::BitcastIntToFloat { .. }
                    | IrInst::Select { .. }
                    | IrInst::BinOp { .. }
                    | IrInst::UnaryOp { .. }
                    | IrInst::Clamp { .. }
                    | IrInst::PercentRound { .. } => {}
                    _ => continue 'search,
                }
            }
            must_written_out.insert(bi, cur_written);
        }
        // Any slot written conditionally (not on every path through the body) carries state
        // from prior iterations and must be treated as part of state `S`.
        let latch_must = &must_written_out[&latch_idx];
        for &s in &written_slots {
            if !latch_must.contains(&s) {
                read_before_write.insert(s);
            }
        }
        if !written_slots.contains(&counter_slot) || !read_before_write.contains(&counter_slot) {
            continue;
        }

        // Helper: check whether a candidate slot `cand` is a pure additive accumulator
        // (`cand = cand + term` or `cand = cand - term`, never read for anything else).
        let is_pure_accumulator = |cand: SlotId| -> bool {
            let Some(&(_, ty)) = func.slots.get(cand.0 as usize) else {
                return false;
            };
            if !matches!(ty, IrType::Int | IrType::Float) {
                return false;
            }
            let mut acc_vregs: HashSet<VReg> = HashSet::new();
            let mut updated_vregs: HashSet<VReg> = HashSet::new();
            let mut updates = 0usize;
            for &bi in &body_indices {
                let blk = &func.blocks[bi];
                for inst in &blk.insts {
                    match *inst {
                        IrInst::LoadSlot { dst, slot } if slot == cand => {
                            acc_vregs.insert(dst);
                        }
                        IrInst::Copy { dst, src } => {
                            if acc_vregs.contains(&src) {
                                acc_vregs.insert(dst);
                            }
                            if updated_vregs.contains(&src) {
                                updated_vregs.insert(dst);
                            }
                        }
                        IrInst::BinOp { dst, op, lhs, rhs } => {
                            let l_acc = acc_vregs.contains(&lhs);
                            let r_acc = acc_vregs.contains(&rhs);
                            if l_acc && r_acc {
                                return false;
                            }
                            if l_acc || r_acc {
                                if op == IrBinOp::Add || (op == IrBinOp::Sub && l_acc) {
                                    if ty == IrType::Float && !dom[latch_idx][bi] {
                                        return false;
                                    }
                                    acc_vregs.insert(dst);
                                    updated_vregs.insert(dst);
                                } else {
                                    return false;
                                }
                            }
                        }
                        IrInst::StoreSlot { slot, val } => {
                            if slot == cand {
                                if !updated_vregs.contains(&val) {
                                    return false;
                                }
                                if ty == IrType::Float && !dom[latch_idx][bi] {
                                    return false;
                                }
                                updates += 1;
                            } else if acc_vregs.contains(&val) {
                                return false;
                            }
                        }
                        _ => {
                            for op in inst_operands_readonly(inst) {
                                if acc_vregs.contains(&op) {
                                    return false;
                                }
                            }
                        }
                    }
                }
                if let IrTerminator::Branch { cond: bc, .. } = blk.term
                    && acc_vregs.contains(&bc)
                {
                    return false;
                }
            }
            updates >= 1
        };

        let mut int_acc_slots: Vec<SlotId> = Vec::new();
        let mut float_acc_slots: Vec<SlotId> = Vec::new();
        let mut state_slots: Vec<SlotId> = Vec::new();
        for &slot in &read_before_write {
            if slot == counter_slot {
                continue;
            }
            let Some(&(_, ty)) = func.slots.get(slot.0 as usize) else {
                continue 'search;
            };
            if !matches!(ty, IrType::Int | IrType::Float | IrType::Bool) {
                continue 'search;
            }
            if is_pure_accumulator(slot) {
                if ty == IrType::Int {
                    int_acc_slots.push(slot);
                } else if ty == IrType::Float {
                    float_acc_slots.push(slot);
                } else {
                    continue 'search;
                }
            } else {
                state_slots.push(slot);
            }
        }

        if state_slots.is_empty() || state_slots.len() > 4 || int_acc_slots.len() > 4 {
            continue;
        }
        if want_float_acc {
            if float_acc_slots.len() != 1 {
                continue;
            }
        } else if !float_acc_slots.is_empty() {
            continue;
        }

        let state_set: HashSet<SlotId> = state_slots.iter().copied().collect();
        let int_acc_set: HashSet<SlotId> = int_acc_slots.iter().copied().collect();
        let float_acc_slot = float_acc_slots.first().copied();

        // Final strict dependency verification across `body_indices` in topological order.
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Dep {
            Pure,
            ConstOne,
            Counter,
            CounterPlusOne,
            IntAcc(SlotId),
            FloatAcc(SlotId),
        }

        let mut vdep: HashMap<VReg, Dep> = HashMap::new();
        let mut counter_stores = 0usize;
        let mut float_terms: Vec<(VReg, bool)> = Vec::new();

        for &bi in &body_indices {
            let blk = &func.blocks[bi];
            for inst in &blk.insts {
                let get_dep = |r: VReg, map: &HashMap<VReg, Dep>| -> Option<Dep> {
                    if let Some(&d) = map.get(&r) {
                        return Some(d);
                    }
                    if !loop_defs.contains(&r) {
                        if const_ints.get(&r) == Some(&1) {
                            return Some(Dep::ConstOne);
                        }
                        return Some(Dep::Pure);
                    }
                    None
                };
                let is_pure = |d: Dep| matches!(d, Dep::Pure | Dep::ConstOne);

                match *inst {
                    IrInst::Nop => {}
                    IrInst::ConstInt { dst, value } => {
                        vdep.insert(dst, if value == 1 { Dep::ConstOne } else { Dep::Pure });
                    }
                    IrInst::ConstFloat { dst, .. } | IrInst::ConstBool { dst, .. } => {
                        vdep.insert(dst, Dep::Pure);
                    }
                    IrInst::Copy { dst, src } => {
                        let Some(d) = get_dep(src, &vdep) else {
                            continue 'search;
                        };
                        vdep.insert(dst, d);
                    }
                    IrInst::BitcastFloatToInt { dst, src }
                    | IrInst::BitcastIntToFloat { dst, src }
                    | IrInst::UnaryOp { dst, src, .. } => {
                        let Some(d) = get_dep(src, &vdep) else {
                            continue 'search;
                        };
                        if !is_pure(d) {
                            continue 'search;
                        }
                        vdep.insert(dst, Dep::Pure);
                    }
                    IrInst::Select {
                        dst,
                        cond: sc,
                        then_val,
                        else_val,
                    } => {
                        let (Some(dc), Some(dt), Some(de)) = (
                            get_dep(sc, &vdep),
                            get_dep(then_val, &vdep),
                            get_dep(else_val, &vdep),
                        ) else {
                            continue 'search;
                        };
                        if !is_pure(dc) || !is_pure(dt) || !is_pure(de) {
                            continue 'search;
                        }
                        vdep.insert(dst, Dep::Pure);
                    }
                    IrInst::Clamp {
                        dst,
                        val,
                        low,
                        high,
                    } => {
                        let (Some(dv), Some(dl), Some(dh)) = (
                            get_dep(val, &vdep),
                            get_dep(low, &vdep),
                            get_dep(high, &vdep),
                        ) else {
                            continue 'search;
                        };
                        if !is_pure(dv) || !is_pure(dl) || !is_pure(dh) {
                            continue 'search;
                        }
                        vdep.insert(dst, Dep::Pure);
                    }
                    IrInst::PercentRound { dst, val, rate, .. } => {
                        let (Some(dv), Some(dr)) = (get_dep(val, &vdep), get_dep(rate, &vdep))
                        else {
                            continue 'search;
                        };
                        if !is_pure(dv) || !is_pure(dr) {
                            continue 'search;
                        }
                        vdep.insert(dst, Dep::Pure);
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        let d = if slot == counter_slot {
                            if counter_stores > 0 {
                                continue 'search;
                            }
                            Dep::Counter
                        } else if int_acc_set.contains(&slot) {
                            Dep::IntAcc(slot)
                        } else if float_acc_slot == Some(slot) {
                            Dep::FloatAcc(slot)
                        } else {
                            Dep::Pure
                        };
                        vdep.insert(dst, d);
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        let (Some(dl), Some(dr)) = (get_dep(lhs, &vdep), get_dep(rhs, &vdep))
                        else {
                            continue 'search;
                        };
                        if is_pure(dl) && is_pure(dr) {
                            vdep.insert(dst, Dep::Pure);
                        } else if op == IrBinOp::Add
                            && ((dl == Dep::Counter && dr == Dep::ConstOne)
                                || (dl == Dep::ConstOne && dr == Dep::Counter))
                        {
                            vdep.insert(dst, Dep::CounterPlusOne);
                        } else if let (Dep::IntAcc(s), true) = (dl, is_pure(dr))
                            && matches!(op, IrBinOp::Add | IrBinOp::Sub)
                        {
                            vdep.insert(dst, Dep::IntAcc(s));
                        } else if let (true, Dep::IntAcc(s)) = (is_pure(dl), dr)
                            && op == IrBinOp::Add
                        {
                            vdep.insert(dst, Dep::IntAcc(s));
                        } else if let (Dep::FloatAcc(s), true) = (dl, is_pure(dr))
                            && matches!(op, IrBinOp::Add | IrBinOp::Sub)
                        {
                            if !dom[latch_idx][bi]
                                || func.vreg_types.get(rhs.0 as usize) != Some(&IrType::Float)
                            {
                                continue 'search;
                            }
                            float_terms.push((rhs, op == IrBinOp::Sub));
                            vdep.insert(dst, Dep::FloatAcc(s));
                        } else if let (true, Dep::FloatAcc(s)) = (is_pure(dl), dr)
                            && op == IrBinOp::Add
                        {
                            if !dom[latch_idx][bi]
                                || func.vreg_types.get(lhs.0 as usize) != Some(&IrType::Float)
                            {
                                continue 'search;
                            }
                            float_terms.push((lhs, false));
                            vdep.insert(dst, Dep::FloatAcc(s));
                        } else {
                            continue 'search;
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        let Some(dv) = get_dep(val, &vdep) else {
                            continue 'search;
                        };
                        if slot == counter_slot {
                            if dv != Dep::CounterPlusOne || !dom[latch_idx][bi] {
                                continue 'search;
                            }
                            counter_stores += 1;
                        } else if int_acc_set.contains(&slot) {
                            if dv != Dep::IntAcc(slot) {
                                continue 'search;
                            }
                        } else if float_acc_slot == Some(slot) {
                            if dv != Dep::FloatAcc(slot) || !dom[latch_idx][bi] {
                                continue 'search;
                            }
                        } else if state_set.contains(&slot) || !read_before_write.contains(&slot) {
                            if !is_pure(dv) {
                                continue 'search;
                            }
                        } else {
                            continue 'search;
                        }
                    }
                    _ => continue 'search,
                }
            }
            if let IrTerminator::Branch { cond: bc, .. } = blk.term {
                let Some(&dc) = vdep.get(&bc) else {
                    if loop_defs.contains(&bc) {
                        continue 'search;
                    } else {
                        continue;
                    }
                };
                if !matches!(dc, Dep::Pure | Dep::ConstOne) {
                    continue 'search;
                }
            }
        }

        if counter_stores != 1 {
            continue;
        }
        if want_float_acc && float_terms.is_empty() {
            continue;
        }

        return Some(AutonomousLoopPlan {
            preheader_idx,
            header_idx,
            body_indices,
            header_id: header.id,
            latch_id: func.blocks[latch_idx].id,
            exit_bb,
            counter_slot,
            limit_vreg,
            limit_const,
            state_slots,
            int_acc_slots,
            float_acc_slot,
            float_terms,
        });
    }

    None
}

fn clone_body_region(
    func: &mut IrFunction,
    orig_blocks: &[IrBlock],
    orig_latch_id: BlockId,
    cont_bb: BlockId,
    alloc_bb: &mut impl FnMut() -> BlockId,
    orig_vreg_types: &[IrType],
    label_prefix: &str,
) -> (BlockId, Vec<IrBlock>, HashMap<VReg, VReg>) {
    let mut bmap: HashMap<BlockId, BlockId> = HashMap::new();
    let mut vmap: HashMap<VReg, VReg> = HashMap::new();
    for blk in orig_blocks {
        bmap.insert(blk.id, alloc_bb());
        for inst in &blk.insts {
            if let Some(dst) = inst.dst() {
                let ty = orig_vreg_types
                    .get(dst.0 as usize)
                    .copied()
                    .unwrap_or(IrType::Int);
                vmap.insert(dst, fresh_vreg(func, ty));
            }
        }
    }
    let mut cloned = Vec::with_capacity(orig_blocks.len());
    for blk in orig_blocks {
        let new_id = bmap[&blk.id];
        let mut insts = Vec::with_capacity(blk.insts.len());
        for inst in &blk.insts {
            if !matches!(inst, IrInst::Nop) {
                insts.push(remap_inst(
                    inst,
                    &mut |r| vmap.get(&r).copied().unwrap_or(r),
                    &mut |s| s,
                ));
            }
        }
        let term = if blk.id == orig_latch_id {
            IrTerminator::Jump(cont_bb)
        } else {
            match &blk.term {
                IrTerminator::Jump(bb) => IrTerminator::Jump(bmap.get(bb).copied().unwrap_or(*bb)),
                IrTerminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => IrTerminator::Branch {
                    cond: vmap.get(cond).copied().unwrap_or(*cond),
                    then_bb: bmap.get(then_bb).copied().unwrap_or(*then_bb),
                    else_bb: bmap.get(else_bb).copied().unwrap_or(*else_bb),
                },
                IrTerminator::Return(v) => {
                    IrTerminator::Return(v.map(|r| vmap.get(&r).copied().unwrap_or(r)))
                }
                IrTerminator::Trap(msg) => IrTerminator::Trap(msg.clone()),
            }
        };
        cloned.push(IrBlock {
            id: new_id,
            label: format!("{label_prefix}_{}", new_id.0),
            insts,
            term,
        });
    }
    let entry_id = bmap[&orig_blocks[0].id];
    (entry_id, cloned, vmap)
}

fn emit_limit_vreg(
    func: &mut IrFunction,
    out: &mut Vec<IrInst>,
    limit_vreg: Option<VReg>,
    limit_const: Option<i64>,
) -> VReg {
    if let Some(lv) = limit_vreg {
        lv
    } else {
        let c = fresh_vreg(func, IrType::Int);
        out.push(IrInst::ConstInt {
            dst: c,
            value: limit_const.unwrap(),
        });
        c
    }
}

fn emit_state_match(
    func: &mut IrFunction,
    out: &mut Vec<IrInst>,
    state_slots: &[SlotId],
    anchor_slots: &[SlotId],
) -> VReg {
    let mut acc_eq: Option<VReg> = None;
    for (&s, &a) in state_slots.iter().zip(anchor_slots) {
        let ty = func.slots[s.0 as usize].1;
        let cur = fresh_vreg(func, ty);
        let anc = fresh_vreg(func, ty);
        out.push(IrInst::LoadSlot { dst: cur, slot: s });
        out.push(IrInst::LoadSlot { dst: anc, slot: a });
        let eq = fresh_vreg(func, IrType::Bool);
        if ty == IrType::Float {
            let cb = fresh_vreg(func, IrType::Int);
            let ab = fresh_vreg(func, IrType::Int);
            out.push(IrInst::BitcastFloatToInt { dst: cb, src: cur });
            out.push(IrInst::BitcastFloatToInt { dst: ab, src: anc });
            out.push(IrInst::BinOp {
                dst: eq,
                op: IrBinOp::Eq,
                lhs: cb,
                rhs: ab,
            });
        } else {
            out.push(IrInst::BinOp {
                dst: eq,
                op: IrBinOp::Eq,
                lhs: cur,
                rhs: anc,
            });
        }
        acc_eq = Some(if let Some(prev) = acc_eq {
            let both = fresh_vreg(func, IrType::Bool);
            out.push(IrInst::BinOp {
                dst: both,
                op: IrBinOp::And,
                lhs: prev,
                rhs: eq,
            });
            both
        } else {
            eq
        });
    }
    acc_eq.unwrap()
}

/// Accelerates counted single-block modular linear recurrence loops of the form
/// `s = (s * a + b) % m` (with optional wrapping `i64` accumulators `acc += s` or `acc -= s`)
/// into `IrInst::ModLinearSum` (16-wide SIMD Barrett reduction / multi-stream vectorization
/// in the native and Wasm backends) plus O(log N) state exponentiation when `s` is live
/// after the loop.
///
/// Soundness: peels 1 iteration using the original body instructions, then checks at runtime
/// that `s_1 >= 0` (which guarantees `0 <= s_1 < m` since `s_1 = (...) % m`) and `i_1 >= 0`
/// (guaranteeing `limit - i_1` does not overflow `i64`), while verifying at compile time that
/// `(m - 1) * a + b <= i64::MAX` and `2 <= m <= i32::MAX`. Any negative/overflowing initial
/// state falls back to the untouched original scalar loop.
fn accelerate_modular_linear_recurrence(func: &mut IrFunction, report: &mut OptimizationReport) {
    struct ModAcc {
        slot: SlotId,
        is_pre: bool,
        is_sub: bool,
    }
    struct ModLinearPlan {
        preheader_idx: usize,
        header_idx: usize,
        body_idx: usize,
        header_id: BlockId,
        exit_bb: BlockId,
        counter_slot: SlotId,
        limit_vreg: Option<VReg>,
        limit_const: Option<i64>,
        state_slot: SlotId,
        mul_mod: i64,
        add_mod: i64,
        modulus: i64,
        accs: Vec<ModAcc>,
        state_live_after: bool,
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum MlVal {
        Const(i64),
        Counter,
        CounterPlusOne,
        StateOld,
        StateOldMul(i64),
        StateOldAffine(i64, i64),
        StateNew,
        Acc(SlotId),
        AccUpdated(SlotId, bool, bool),
    }

    let mut seen_headers = HashSet::new();
    for _ in 0..8 {
        let n = func.blocks.len();
        if n < 3 {
            break;
        }
        let indices = block_indices(func);
        let Some(&entry_idx) = indices.get(&BlockId(0)) else {
            break;
        };
        let mut preds = vec![Vec::new(); n];
        for (i, block) in func.blocks.iter().enumerate() {
            for succ in successors(&block.term) {
                if let Some(&s_idx) = indices.get(&succ) {
                    preds[s_idx].push(i);
                }
            }
        }
        let dom = compute_dominators(func, &indices, &preds);

        let mut def_counts: HashMap<VReg, usize> = HashMap::new();
        let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
        let mut const_ints: HashMap<VReg, i64> = HashMap::new();
        for &p in &func.param_vregs {
            *def_counts.entry(p).or_insert(0) += 1;
            def_block.insert(p, None);
        }
        for (b_idx, block) in func.blocks.iter().enumerate() {
            for inst in &block.insts {
                if let Some(dst) = inst.dst() {
                    *def_counts.entry(dst).or_insert(0) += 1;
                    def_block.insert(dst, Some(b_idx));
                }
                if let IrInst::ConstInt { dst, value } = *inst {
                    const_ints.insert(dst, value);
                }
            }
        }

        let mut found: Option<ModLinearPlan> = None;

        'search: for header_idx in 0..n {
            let header = &func.blocks[header_idx];
            if header.id == BlockId(0) || seen_headers.contains(&header.id) {
                continue;
            }
            let IrTerminator::Branch {
                cond,
                then_bb,
                else_bb,
            } = header.term
            else {
                continue;
            };
            let Some(&body_idx) = indices.get(&then_bb) else {
                continue;
            };
            if body_idx == header_idx
                || preds[body_idx].len() != 1
                || preds[body_idx][0] != header_idx
                || func.blocks[body_idx].term != IrTerminator::Jump(header.id)
                || preds[header_idx].len() != 2
            {
                continue;
            }
            let preheader_idx = if preds[header_idx][0] == body_idx {
                preds[header_idx][1]
            } else if preds[header_idx][1] == body_idx {
                preds[header_idx][0]
            } else {
                continue;
            };
            if func.blocks[preheader_idx].term != IrTerminator::Jump(header.id)
                || !dom[preheader_idx][entry_idx]
                || !dom[body_idx][header_idx]
            {
                continue;
            }

            // Parse strict `counter < limit` header.
            let (counter_slot, limit_vreg, limit_const) = match header.insts.as_slice() {
                [
                    IrInst::LoadSlot {
                        dst: i_reg,
                        slot: c_slot,
                    },
                    IrInst::BinOp {
                        dst: test,
                        op: IrBinOp::Lt,
                        lhs,
                        rhs,
                    },
                ] if *test == cond && *lhs == *i_reg => {
                    let inv = def_counts.get(rhs) == Some(&1)
                        && match def_block.get(rhs) {
                            Some(None) => true,
                            Some(Some(db)) => dom[preheader_idx][*db],
                            None => false,
                        };
                    if !inv || is_float_vreg(&func.vreg_types, *rhs) {
                        continue;
                    }
                    (*c_slot, Some(*rhs), const_ints.get(rhs).copied())
                }
                [
                    IrInst::LoadSlot {
                        dst: i_reg,
                        slot: c_slot,
                    },
                    IrInst::ConstInt {
                        dst: c_dst,
                        value: c_val,
                    },
                    IrInst::BinOp {
                        dst: test,
                        op: IrBinOp::Lt,
                        lhs,
                        rhs,
                    },
                ] if *test == cond && *lhs == *i_reg && *rhs == *c_dst => {
                    (*c_slot, None, Some(*c_val))
                }
                _ => continue,
            };
            if func.slots.get(counter_slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
                continue;
            }

            let body = &func.blocks[body_idx];
            if body.insts.is_empty() || body.insts.len() > 48 {
                continue;
            }
            // Ensure no VReg defined in `body` escapes `body`.
            let body_defs: HashSet<VReg> = body.insts.iter().filter_map(IrInst::dst).collect();
            let used_outside = func.blocks.iter().enumerate().any(|(bi, blk)| {
                if bi == body_idx {
                    return false;
                }
                blk.insts
                    .iter()
                    .any(|inst| inst_operands_readonly(inst).iter().any(|r| body_defs.contains(r)))
                    || match blk.term {
                        IrTerminator::Branch { cond, .. } => body_defs.contains(&cond),
                        IrTerminator::Return(Some(r)) => body_defs.contains(&r),
                        _ => false,
                    }
            });
            if used_outside {
                continue;
            }

            // First pass: check instruction whitelist, collect store counts, and find the single
            // candidate state slot written by a `% const_m` expression.
            let mut store_counts: HashMap<SlotId, usize> = HashMap::new();
            let mut local_mod_defs: HashSet<VReg> = HashSet::new();
            let mut copy_map: HashMap<VReg, VReg> = HashMap::new();
            let mut mod_slots: Vec<SlotId> = Vec::new();
            for inst in &body.insts {
                match *inst {
                    IrInst::Nop | IrInst::ConstInt { .. } | IrInst::LoadSlot { .. } => {}
                    IrInst::Copy { dst, src } => {
                        let root = copy_map.get(&src).copied().unwrap_or(src);
                        copy_map.insert(dst, root);
                    }
                    IrInst::AssertNonZero { .. } => {}
                    IrInst::BinOp { dst, op, .. }
                        if !is_float_inst(&func.vreg_types, inst)
                            && matches!(
                                op,
                                IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul | IrBinOp::Mod
                            ) =>
                    {
                        if op == IrBinOp::Mod {
                            local_mod_defs.insert(dst);
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        if func.slots.get(slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
                            continue 'search;
                        }
                        *store_counts.entry(slot).or_insert(0) += 1;
                        let root = copy_map.get(&val).copied().unwrap_or(val);
                        if local_mod_defs.contains(&root) {
                            mod_slots.push(slot);
                        }
                    }
                    _ => continue 'search,
                }
            }
            if store_counts.get(&counter_slot) != Some(&1)
                || store_counts.values().any(|&c| c != 1)
                || mod_slots.len() != 1
            {
                continue;
            }
            let state_slot = mod_slots[0];
            if state_slot == counter_slot {
                continue;
            }

            // Second pass: symbolically verify counter, modular linear state, and accumulators.
            let mut vals: HashMap<VReg, MlVal> = HashMap::new();
            let mut counter_stored = false;
            let mut state_stored = false;
            let mut state_params: Option<(i64, i64, i64)> = None;
            let mut acc_stored: HashSet<SlotId> = HashSet::new();
            let mut accs: Vec<ModAcc> = Vec::new();

            let lookup = |r: VReg, vals: &HashMap<VReg, MlVal>| -> Option<MlVal> {
                if let Some(&v) = vals.get(&r) {
                    return Some(v);
                }
                if def_counts.get(&r) == Some(&1)
                    && matches!(def_block.get(&r), Some(Some(db)) if dom[preheader_idx][*db])
                    && let Some(&c) = const_ints.get(&r)
                {
                    return Some(MlVal::Const(c));
                }
                None
            };

            for inst in &body.insts {
                match *inst {
                    IrInst::Nop => {}
                    IrInst::ConstInt { dst, value } => {
                        vals.insert(dst, MlVal::Const(value));
                    }
                    IrInst::Copy { dst, src } => {
                        let Some(v) = lookup(src, &vals) else {
                            continue 'search;
                        };
                        vals.insert(dst, v);
                    }
                    IrInst::AssertNonZero { val, .. } => {
                        if !matches!(lookup(val, &vals), Some(MlVal::Const(c)) if c != 0) {
                            continue 'search;
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if slot == counter_slot {
                            if counter_stored {
                                continue 'search;
                            }
                            vals.insert(dst, MlVal::Counter);
                        } else if slot == state_slot {
                            vals.insert(
                                dst,
                                if state_stored {
                                    MlVal::StateNew
                                } else {
                                    MlVal::StateOld
                                },
                            );
                        } else if store_counts.contains_key(&slot) {
                            if acc_stored.contains(&slot) {
                                continue 'search;
                            }
                            vals.insert(dst, MlVal::Acc(slot));
                        } else {
                            continue 'search;
                        }
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        let (Some(lv), Some(rv)) = (lookup(lhs, &vals), lookup(rhs, &vals)) else {
                            continue 'search;
                        };
                        let res = match (op, lv, rv) {
                            (IrBinOp::Add, MlVal::Counter, MlVal::Const(1))
                            | (IrBinOp::Add, MlVal::Const(1), MlVal::Counter) => {
                                MlVal::CounterPlusOne
                            }
                            (IrBinOp::Mul, MlVal::StateOld, MlVal::Const(a))
                            | (IrBinOp::Mul, MlVal::Const(a), MlVal::StateOld)
                                if a >= 1 =>
                            {
                                MlVal::StateOldMul(a)
                            }
                            (IrBinOp::Add, MlVal::StateOld, MlVal::Const(b))
                            | (IrBinOp::Add, MlVal::Const(b), MlVal::StateOld)
                                if b >= 0 =>
                            {
                                MlVal::StateOldAffine(1, b)
                            }
                            (IrBinOp::Add, MlVal::StateOldMul(a), MlVal::Const(b))
                            | (IrBinOp::Add, MlVal::Const(b), MlVal::StateOldMul(a))
                                if b >= 0 =>
                            {
                                MlVal::StateOldAffine(a, b)
                            }
                            (IrBinOp::Mod, MlVal::StateOldMul(a), MlVal::Const(m))
                                if (2..=i32::MAX as i64).contains(&m) =>
                            {
                                if state_params.is_some() {
                                    continue 'search;
                                }
                                state_params = Some((a, 0, m));
                                MlVal::StateNew
                            }
                            (IrBinOp::Mod, MlVal::StateOldAffine(a, b), MlVal::Const(m))
                                if (2..=i32::MAX as i64).contains(&m) =>
                            {
                                if state_params.is_some() {
                                    continue 'search;
                                }
                                state_params = Some((a, b, m));
                                MlVal::StateNew
                            }
                            (IrBinOp::Add, MlVal::Acc(s), MlVal::StateNew)
                            | (IrBinOp::Add, MlVal::StateNew, MlVal::Acc(s)) => {
                                MlVal::AccUpdated(s, false, false)
                            }
                            (IrBinOp::Sub, MlVal::Acc(s), MlVal::StateNew) => {
                                MlVal::AccUpdated(s, false, true)
                            }
                            (IrBinOp::Add, MlVal::Acc(s), MlVal::StateOld)
                            | (IrBinOp::Add, MlVal::StateOld, MlVal::Acc(s)) => {
                                MlVal::AccUpdated(s, true, false)
                            }
                            (IrBinOp::Sub, MlVal::Acc(s), MlVal::StateOld) => {
                                MlVal::AccUpdated(s, true, true)
                            }
                            _ => continue 'search,
                        };
                        vals.insert(dst, res);
                    }
                    IrInst::StoreSlot { slot, val } => {
                        let Some(v) = lookup(val, &vals) else {
                            continue 'search;
                        };
                        if slot == counter_slot {
                            if v != MlVal::CounterPlusOne || counter_stored {
                                continue 'search;
                            }
                            counter_stored = true;
                        } else if slot == state_slot {
                            if v != MlVal::StateNew || state_stored {
                                continue 'search;
                            }
                            state_stored = true;
                        } else if let MlVal::AccUpdated(s, is_pre, is_sub) = v
                            && s == slot
                            && acc_stored.insert(slot)
                        {
                            accs.push(ModAcc {
                                slot,
                                is_pre,
                                is_sub,
                            });
                        } else {
                            continue 'search;
                        }
                    }
                    _ => continue 'search,
                }
            }

            let Some((a, b, m)) = state_params else {
                continue;
            };
            if !counter_stored || !state_stored || acc_stored.len() + 2 != store_counts.len() {
                continue;
            }
            // Compile-time no-overflow proof for `0 <= s < m`: `(m - 1) * a + b <= i64::MAX`.
            if (i128::from(m - 1))
                .checked_mul(i128::from(a))
                .and_then(|p| p.checked_add(i128::from(b)))
                .is_none_or(|max_v| max_v > i128::from(i64::MAX))
            {
                continue;
            }

            // Check whether `state_slot` is read anywhere reachable after `exit_bb`
            // (or if this loop is nested inside an outer loop that can re-enter `header`).
            let body_id = body.id;
            let mut post_reach = HashSet::new();
            let mut queue = vec![else_bb];
            while let Some(bid) = queue.pop() {
                if post_reach.insert(bid)
                    && let Some(&bi) = indices.get(&bid)
                {
                    for succ in successors(&func.blocks[bi].term) {
                        if succ != body_id {
                            queue.push(succ);
                        }
                    }
                }
            }
            let state_live_after = post_reach.contains(&header.id)
                || post_reach.iter().any(|bid| {
                    indices.get(bid).is_some_and(|&bi| {
                        func.blocks[bi]
                            .insts
                            .iter()
                            .any(|inst| matches!(*inst, IrInst::LoadSlot { slot, .. } if slot == state_slot))
                    })
                });

            found = Some(ModLinearPlan {
                preheader_idx,
                header_idx,
                body_idx,
                header_id: header.id,
                exit_bb: else_bb,
                counter_slot,
                limit_vreg,
                limit_const,
                state_slot,
                mul_mod: a % m,
                add_mod: b % m,
                modulus: m,
                accs,
                state_live_after,
            });
            break;
        }

        let Some(plan) = found else {
            break;
        };
        seen_headers.insert(plan.header_id);
        let _ = plan.header_idx;

        let orig_body_block = func.blocks[plan.body_idx].clone();
        let orig_vreg_types = func.vreg_types.clone();

        let mut next_bid = func.blocks.iter().map(|b| b.id.0).max().unwrap_or(0) + 1;
        let mut alloc_bb = || {
            let id = BlockId(next_bid);
            next_bid += 1;
            id
        };

        let check_id = alloc_bb();
        let peel_after_id = alloc_bb();
        let guard_id = alloc_bb();
        let fast_id = alloc_bb();
        let (peel_entry_id, peel_blocks, _) = clone_body_region(
            func,
            &[orig_body_block],
            func.blocks[plan.body_idx].id,
            peel_after_id,
            &mut alloc_bb,
            &orig_vreg_types,
            "modlin_peel",
        );

        func.blocks[plan.preheader_idx].term = IrTerminator::Jump(check_id);

        // modlin_check: if i < limit -> peel_entry else -> exit_bb
        let mut chk_insts = Vec::new();
        let i0 = fresh_vreg(func, IrType::Int);
        chk_insts.push(IrInst::LoadSlot {
            dst: i0,
            slot: plan.counter_slot,
        });
        let lim0 = emit_limit_vreg(func, &mut chk_insts, plan.limit_vreg, plan.limit_const);
        let has_iter = fresh_vreg(func, IrType::Bool);
        chk_insts.push(IrInst::BinOp {
            dst: has_iter,
            op: IrBinOp::Lt,
            lhs: i0,
            rhs: lim0,
        });

        // modlin_peel_after: if i < limit -> guard else -> exit_bb
        let mut after_insts = Vec::new();
        let i1 = fresh_vreg(func, IrType::Int);
        after_insts.push(IrInst::LoadSlot {
            dst: i1,
            slot: plan.counter_slot,
        });
        let lim1 = emit_limit_vreg(func, &mut after_insts, plan.limit_vreg, plan.limit_const);
        let more = fresh_vreg(func, IrType::Bool);
        after_insts.push(IrInst::BinOp {
            dst: more,
            op: IrBinOp::Lt,
            lhs: i1,
            rhs: lim1,
        });

        // modlin_guard: require s1 >= 0 && i1 >= 0 (else fallback to original scalar header)
        let mut guard_insts = Vec::new();
        let s1 = fresh_vreg(func, IrType::Int);
        let c0 = fresh_vreg(func, IrType::Int);
        let s_ok = fresh_vreg(func, IrType::Bool);
        let i_ok = fresh_vreg(func, IrType::Bool);
        let ok = fresh_vreg(func, IrType::Bool);
        guard_insts.push(IrInst::LoadSlot {
            dst: s1,
            slot: plan.state_slot,
        });
        guard_insts.push(IrInst::ConstInt { dst: c0, value: 0 });
        guard_insts.push(IrInst::BinOp {
            dst: s_ok,
            op: IrBinOp::Gte,
            lhs: s1,
            rhs: c0,
        });
        guard_insts.push(IrInst::BinOp {
            dst: i_ok,
            op: IrBinOp::Gte,
            lhs: i1,
            rhs: c0,
        });
        guard_insts.push(IrInst::BinOp {
            dst: ok,
            op: IrBinOp::And,
            lhs: s_ok,
            rhs: i_ok,
        });

        // modlin_fast: compute rem = lim - i1, invoke ModLinearSum, update accs & counter.
        let mut fast_insts = Vec::new();
        let lim2 = emit_limit_vreg(func, &mut fast_insts, plan.limit_vreg, plan.limit_const);
        let rem = fresh_vreg(func, IrType::Int);
        fast_insts.push(IrInst::BinOp {
            dst: rem,
            op: IrBinOp::Sub,
            lhs: lim2,
            rhs: i1,
        });

        let has_post = plan.accs.iter().any(|a| !a.is_pre);
        let has_pre = plan.accs.iter().any(|a| a.is_pre);

        let post_delta = if has_post {
            let d = fresh_vreg(func, IrType::Int);
            fast_insts.push(IrInst::ModLinearSum {
                dst: d,
                init: s1,
                mul: plan.mul_mod,
                add: plan.add_mod,
                modulus: plan.modulus,
                steps: rem,
            });
            Some(d)
        } else {
            None
        };

        let pre_delta = if has_pre {
            let c1 = fresh_vreg(func, IrType::Int);
            let rem_m1 = fresh_vreg(func, IrType::Int);
            let tail = fresh_vreg(func, IrType::Int);
            let total = fresh_vreg(func, IrType::Int);
            fast_insts.push(IrInst::ConstInt { dst: c1, value: 1 });
            fast_insts.push(IrInst::BinOp {
                dst: rem_m1,
                op: IrBinOp::Sub,
                lhs: rem,
                rhs: c1,
            });
            fast_insts.push(IrInst::ModLinearSum {
                dst: tail,
                init: s1,
                mul: plan.mul_mod,
                add: plan.add_mod,
                modulus: plan.modulus,
                steps: rem_m1,
            });
            fast_insts.push(IrInst::BinOp {
                dst: total,
                op: IrBinOp::Add,
                lhs: s1,
                rhs: tail,
            });
            Some(total)
        } else {
            None
        };

        for acc in &plan.accs {
            let delta = if acc.is_pre {
                pre_delta.unwrap()
            } else {
                post_delta.unwrap()
            };
            let cur_acc = fresh_vreg(func, IrType::Int);
            let new_acc = fresh_vreg(func, IrType::Int);
            fast_insts.push(IrInst::LoadSlot {
                dst: cur_acc,
                slot: acc.slot,
            });
            fast_insts.push(IrInst::BinOp {
                dst: new_acc,
                op: if acc.is_sub {
                    IrBinOp::Sub
                } else {
                    IrBinOp::Add
                },
                lhs: cur_acc,
                rhs: delta,
            });
            fast_insts.push(IrInst::StoreSlot {
                slot: acc.slot,
                val: new_acc,
            });
        }
        fast_insts.push(IrInst::StoreSlot {
            slot: plan.counter_slot,
            val: lim2,
        });

        let mut pow_blocks = Vec::new();
        let fast_term = if plan.state_live_after {
            let pow_head_id = alloc_bb();
            let pow_body_id = alloc_bb();
            let pow_done_id = alloc_bb();

            let e_slot = fresh_slot(func, "__modlin_e".into(), IrType::Int);
            let a_slot = fresh_slot(func, "__modlin_a".into(), IrType::Int);
            let b_slot = fresh_slot(func, "__modlin_b".into(), IrType::Int);
            let s_slot = fresh_slot(func, "__modlin_s".into(), IrType::Int);

            let ca = fresh_vreg(func, IrType::Int);
            let cb = fresh_vreg(func, IrType::Int);
            fast_insts.push(IrInst::ConstInt {
                dst: ca,
                value: plan.mul_mod,
            });
            fast_insts.push(IrInst::ConstInt {
                dst: cb,
                value: plan.add_mod,
            });
            fast_insts.push(IrInst::StoreSlot {
                slot: e_slot,
                val: rem,
            });
            fast_insts.push(IrInst::StoreSlot {
                slot: a_slot,
                val: ca,
            });
            fast_insts.push(IrInst::StoreSlot {
                slot: b_slot,
                val: cb,
            });
            fast_insts.push(IrInst::StoreSlot {
                slot: s_slot,
                val: s1,
            });

            // pow_head: if e > 0 -> pow_body else -> pow_done
            let mut ph_insts = Vec::new();
            let cur_e = fresh_vreg(func, IrType::Int);
            let z0 = fresh_vreg(func, IrType::Int);
            let e_pos = fresh_vreg(func, IrType::Bool);
            ph_insts.push(IrInst::LoadSlot {
                dst: cur_e,
                slot: e_slot,
            });
            ph_insts.push(IrInst::ConstInt { dst: z0, value: 0 });
            ph_insts.push(IrInst::BinOp {
                dst: e_pos,
                op: IrBinOp::Gt,
                lhs: cur_e,
                rhs: z0,
            });

            // pow_body: branchless modular affine squaring step
            let mut pb_insts = Vec::new();
            let eb = fresh_vreg(func, IrType::Int);
            let ab = fresh_vreg(func, IrType::Int);
            let bb = fresh_vreg(func, IrType::Int);
            let sb = fresh_vreg(func, IrType::Int);
            let c2 = fresh_vreg(func, IrType::Int);
            let cm = fresh_vreg(func, IrType::Int);
            let z1 = fresh_vreg(func, IrType::Int);
            let bit = fresh_vreg(func, IrType::Int);
            let is_odd = fresh_vreg(func, IrType::Bool);
            let sa = fresh_vreg(func, IrType::Int);
            let sab = fresh_vreg(func, IrType::Int);
            let s_step = fresh_vreg(func, IrType::Int);
            let s_next = fresh_vreg(func, IrType::Int);
            let ab_mul = fresh_vreg(func, IrType::Int);
            let ab_add = fresh_vreg(func, IrType::Int);
            let b_next = fresh_vreg(func, IrType::Int);
            let aa = fresh_vreg(func, IrType::Int);
            let a_next = fresh_vreg(func, IrType::Int);
            let e_next = fresh_vreg(func, IrType::Int);

            pb_insts.push(IrInst::LoadSlot {
                dst: eb,
                slot: e_slot,
            });
            pb_insts.push(IrInst::LoadSlot {
                dst: ab,
                slot: a_slot,
            });
            pb_insts.push(IrInst::LoadSlot {
                dst: bb,
                slot: b_slot,
            });
            pb_insts.push(IrInst::LoadSlot {
                dst: sb,
                slot: s_slot,
            });
            pb_insts.push(IrInst::ConstInt { dst: c2, value: 2 });
            pb_insts.push(IrInst::ConstInt {
                dst: cm,
                value: plan.modulus,
            });
            pb_insts.push(IrInst::ConstInt { dst: z1, value: 0 });
            pb_insts.push(IrInst::BinOp {
                dst: bit,
                op: IrBinOp::Mod,
                lhs: eb,
                rhs: c2,
            });
            pb_insts.push(IrInst::BinOp {
                dst: is_odd,
                op: IrBinOp::Neq,
                lhs: bit,
                rhs: z1,
            });
            pb_insts.push(IrInst::BinOp {
                dst: sa,
                op: IrBinOp::Mul,
                lhs: sb,
                rhs: ab,
            });
            pb_insts.push(IrInst::BinOp {
                dst: sab,
                op: IrBinOp::Add,
                lhs: sa,
                rhs: bb,
            });
            pb_insts.push(IrInst::BinOp {
                dst: s_step,
                op: IrBinOp::Mod,
                lhs: sab,
                rhs: cm,
            });
            pb_insts.push(IrInst::Select {
                dst: s_next,
                cond: is_odd,
                then_val: s_step,
                else_val: sb,
            });
            pb_insts.push(IrInst::StoreSlot {
                slot: s_slot,
                val: s_next,
            });
            pb_insts.push(IrInst::BinOp {
                dst: ab_mul,
                op: IrBinOp::Mul,
                lhs: ab,
                rhs: bb,
            });
            pb_insts.push(IrInst::BinOp {
                dst: ab_add,
                op: IrBinOp::Add,
                lhs: ab_mul,
                rhs: bb,
            });
            pb_insts.push(IrInst::BinOp {
                dst: b_next,
                op: IrBinOp::Mod,
                lhs: ab_add,
                rhs: cm,
            });
            pb_insts.push(IrInst::BinOp {
                dst: aa,
                op: IrBinOp::Mul,
                lhs: ab,
                rhs: ab,
            });
            pb_insts.push(IrInst::BinOp {
                dst: a_next,
                op: IrBinOp::Mod,
                lhs: aa,
                rhs: cm,
            });
            pb_insts.push(IrInst::BinOp {
                dst: e_next,
                op: IrBinOp::Div,
                lhs: eb,
                rhs: c2,
            });
            pb_insts.push(IrInst::StoreSlot {
                slot: b_slot,
                val: b_next,
            });
            pb_insts.push(IrInst::StoreSlot {
                slot: a_slot,
                val: a_next,
            });
            pb_insts.push(IrInst::StoreSlot {
                slot: e_slot,
                val: e_next,
            });

            // pow_done: write final state to state_slot -> exit_bb
            let s_fin = fresh_vreg(func, IrType::Int);
            let pd_insts = vec![
                IrInst::LoadSlot {
                    dst: s_fin,
                    slot: s_slot,
                },
                IrInst::StoreSlot {
                    slot: plan.state_slot,
                    val: s_fin,
                },
            ];

            pow_blocks.push(IrBlock {
                id: pow_head_id,
                label: format!("modlin_pow_h_{}", pow_head_id.0),
                insts: ph_insts,
                term: IrTerminator::Branch {
                    cond: e_pos,
                    then_bb: pow_body_id,
                    else_bb: pow_done_id,
                },
            });
            pow_blocks.push(IrBlock {
                id: pow_body_id,
                label: format!("modlin_pow_b_{}", pow_body_id.0),
                insts: pb_insts,
                term: IrTerminator::Jump(pow_head_id),
            });
            pow_blocks.push(IrBlock {
                id: pow_done_id,
                label: format!("modlin_pow_d_{}", pow_done_id.0),
                insts: pd_insts,
                term: IrTerminator::Jump(plan.exit_bb),
            });
            IrTerminator::Jump(pow_head_id)
        } else {
            IrTerminator::Jump(plan.exit_bb)
        };

        func.blocks.push(IrBlock {
            id: check_id,
            label: format!("modlin_chk_{}", check_id.0),
            insts: chk_insts,
            term: IrTerminator::Branch {
                cond: has_iter,
                then_bb: peel_entry_id,
                else_bb: plan.exit_bb,
            },
        });
        func.blocks.extend(peel_blocks);
        func.blocks.push(IrBlock {
            id: peel_after_id,
            label: format!("modlin_after_{}", peel_after_id.0),
            insts: after_insts,
            term: IrTerminator::Branch {
                cond: more,
                then_bb: guard_id,
                else_bb: plan.exit_bb,
            },
        });
        func.blocks.push(IrBlock {
            id: guard_id,
            label: format!("modlin_grd_{}", guard_id.0),
            insts: guard_insts,
            term: IrTerminator::Branch {
                cond: ok,
                then_bb: fast_id,
                else_bb: plan.header_id,
            },
        });
        func.blocks.push(IrBlock {
            id: fast_id,
            label: format!("modlin_fast_{}", fast_id.0),
            insts: fast_insts,
            term: fast_term,
        });
        func.blocks.extend(pow_blocks);

        report.modular_recurrences_accelerated += 1;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ModularLinearPeriod {
    period: i64,
    cycle_sum: i64,
    fixed_point: Option<i64>,
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn mod_pow_u128(mut base: u128, mut exp: u64, m: u128) -> u128 {
    let mut acc = 1u128 % m;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * base) % m;
        }
        base = (base * base) % m;
        exp >>= 1;
    }
    acc
}

fn mod_inv_u64(a: u64, m: u64) -> Option<u64> {
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (i128::from(m), i128::from(a % m));
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += i128::from(m);
    }
    Some(t as u64)
}

fn distinct_prime_factors_u64(mut n: u64) -> Vec<u64> {
    let mut factors = Vec::new();
    if n % 2 == 0 {
        factors.push(2);
        while n % 2 == 0 {
            n /= 2;
        }
    }
    let mut d = 3u64;
    while d * d <= n {
        if n % d == 0 {
            factors.push(d);
            while n % d == 0 {
                n /= d;
            }
        }
        d += 2;
    }
    if n > 1 {
        factors.push(n);
    }
    factors
}

fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut d = 5u64;
    while d * d <= n {
        if n % d == 0 || n % (d + 2) == 0 {
            return false;
        }
        d += 6;
    }
    true
}

fn eval_mod_linear_sum_small(init: i64, mul: i64, add: i64, modulus: i64, steps: i64) -> i64 {
    let m = i128::from(modulus);
    let a = i128::from(mul);
    let b = i128::from(add);
    let mut s = i128::from(init);
    let mut total = 0i64;
    for _ in 0..steps {
        s = (s * a + b) % m;
        total = total.wrapping_add(s as i64);
    }
    total
}

fn affine_pow_const(init: i64, mul: i64, add: i64, modulus: i64, mut steps: i64) -> i64 {
    let m = u128::from(modulus as u64);
    let mut a = u128::from(mul.rem_euclid(modulus) as u64);
    let mut b = u128::from(add.rem_euclid(modulus) as u64);
    let mut s = u128::from(init.rem_euclid(modulus) as u64);
    while steps > 0 {
        if steps & 1 == 1 {
            s = (s * a + b) % m;
        }
        b = (a * b + b) % m;
        a = (a * a) % m;
        steps >>= 1;
    }
    s as i64
}

/// Exact algebraic period classifier for `f(s) = (mul * s + add) % modulus` (`2 <= m <= i32::MAX`):
/// - Theorem A (Hull-Dobell): full single cycle of length `m`, cycle sum `m * (m - 1) / 2`.
/// - Theorem B (Prime primitive root): unique fixed point `s_fix`, unique `(p - 1)`-cycle,
///   cycle sum `p * (p - 1) / 2 - s_fix`.
/// - Theorem C (Odd prime pure multiplicative even order `P`): fixed point `0`, `s_k + s_{k+P/2} = p`,
///   cycle sum `(P / 2) * p`.
fn analyze_modular_linear_period(mul: i64, add: i64, modulus: i64) -> Option<ModularLinearPeriod> {
    if modulus < 2 || modulus > i64::from(i32::MAX) {
        return None;
    }
    let m = modulus as u64;
    let a = mul.rem_euclid(modulus) as u64;
    let b = add.rem_euclid(modulus) as u64;

    if b > 0 && gcd_u64(b, m) == 1 && a >= 1 {
        let am1 = a - 1;
        let primes = distinct_prime_factors_u64(m);
        if primes.iter().all(|&p| am1 % p == 0) && (m % 4 != 0 || am1 % 4 == 0) {
            let cycle_sum = ((u128::from(m) * u128::from(m - 1)) / 2) as i64;
            return Some(ModularLinearPeriod {
                period: modulus,
                cycle_sum,
                fixed_point: None,
            });
        }
    }

    if a >= 2 && is_prime_u64(m) {
        let p = m;
        let pm1 = p - 1;
        let factors = distinct_prime_factors_u64(pm1);
        let mut ord = pm1;
        for &f in &factors {
            while ord % f == 0 && mod_pow_u128(u128::from(a), ord / f, u128::from(p)) == 1 {
                ord /= f;
            }
        }
        if ord == pm1 {
            let one_minus_a = (p + 1 - a) % p;
            let inv = mod_inv_u64(one_minus_a, p)?;
            let s_fix = ((u128::from(b) * u128::from(inv)) % u128::from(p)) as u64;
            let total_all = (u128::from(p) * u128::from(p - 1)) / 2;
            let cycle_sum = (total_all - u128::from(s_fix)) as i64;
            return Some(ModularLinearPeriod {
                period: pm1 as i64,
                cycle_sum,
                fixed_point: Some(s_fix as i64),
            });
        }
        if b == 0 && p > 2 && ord % 2 == 0 {
            let cycle_sum = ((u128::from(ord / 2) * u128::from(p)) as u64) as i64;
            return Some(ModularLinearPeriod {
                period: ord as i64,
                cycle_sum,
                fixed_point: Some(0),
            });
        }
    }
    None
}

/// Applies exact Euler/Fermat/Hull-Dobell period reduction and half-period reflection to
/// `IrInst::ModLinearSum`, collapsing `N` steps into at most `min(N % P, P - N % P) <= P / 2`
/// steps for both compile-time constant and runtime step counts.
fn reduce_mod_linear_periods(func: &mut IrFunction, report: &mut OptimizationReport) -> bool {
    let mut changed = false;
    let mut handled_dsts: HashSet<VReg> = HashSet::new();

    for _ in 0..16 {
        let mut const_ints: HashMap<VReg, i64> = HashMap::new();
        let mut def_counts: HashMap<VReg, usize> = HashMap::new();
        for &p in &func.param_vregs {
            *def_counts.entry(p).or_insert(0) += 1;
        }
        for block in &func.blocks {
            for inst in &block.insts {
                if let Some(d) = inst.dst() {
                    *def_counts.entry(d).or_insert(0) += 1;
                }
                if let IrInst::ConstInt { dst, value } = *inst {
                    const_ints.insert(dst, value);
                }
            }
        }
        let get_const = |v: VReg| -> Option<i64> {
            if def_counts.get(&v) == Some(&1) {
                const_ints.get(&v).copied()
            } else {
                None
            }
        };

        let mut target: Option<(usize, usize, ModularLinearPeriod)> = None;
        'scan: for (b_idx, block) in func.blocks.iter().enumerate() {
            for (i_idx, inst) in block.insts.iter().enumerate() {
                let IrInst::ModLinearSum {
                    dst,
                    mul,
                    add,
                    modulus,
                    steps,
                    ..
                } = *inst
                else {
                    continue;
                };
                if handled_dsts.contains(&dst) {
                    continue;
                }
                let Some(info) = analyze_modular_linear_period(mul, add, modulus) else {
                    handled_dsts.insert(dst);
                    continue;
                };
                // Leave constant small-step recurrences (`steps <= P / 2`) untouched:
                // zero overhead when no full cycle or reflection applies.
                if let Some(n) = get_const(steps)
                    && n >= 0
                    && n <= info.period / 2
                {
                    handled_dsts.insert(dst);
                    continue;
                }
                target = Some((b_idx, i_idx, info));
                break 'scan;
            }
        }

        let Some((b_idx, i_idx, info)) = target else {
            break;
        };
        let IrInst::ModLinearSum {
            dst,
            init,
            mul,
            add,
            modulus,
            steps,
        } = func.blocks[b_idx].insts[i_idx]
        else {
            unreachable!();
        };
        handled_dsts.insert(dst);

        let p = info.period;
        let half_p = p / 2;
        let cycle_sum = info.cycle_sum;

        // Fast path A: both `init` and `steps` are compile-time constants.
        if let (Some(s0), Some(n)) = (get_const(init), get_const(steps))
            && (0..modulus).contains(&s0)
            && n >= 0
        {
            let replacement: Vec<IrInst> = if info.fixed_point == Some(s0) {
                vec![IrInst::ConstInt {
                    dst,
                    value: n.wrapping_mul(s0),
                }]
            } else {
                let q = n / p;
                let r = n % p;
                if r <= half_p {
                    if r <= 64 {
                        let tail = eval_mod_linear_sum_small(s0, mul, add, modulus, r);
                        vec![IrInst::ConstInt {
                            dst,
                            value: q.wrapping_mul(cycle_sum).wrapping_add(tail),
                        }]
                    } else {
                        let c_r = fresh_vreg(func, IrType::Int);
                        let tail_sum = fresh_vreg(func, IrType::Int);
                        let c_full = fresh_vreg(func, IrType::Int);
                        handled_dsts.insert(tail_sum);
                        vec![
                            IrInst::ConstInt { dst: c_r, value: r },
                            IrInst::ModLinearSum {
                                dst: tail_sum,
                                init,
                                mul,
                                add,
                                modulus,
                                steps: c_r,
                            },
                            IrInst::ConstInt {
                                dst: c_full,
                                value: q.wrapping_mul(cycle_sum),
                            },
                            IrInst::BinOp {
                                dst,
                                op: IrBinOp::Add,
                                lhs: c_full,
                                rhs: tail_sum,
                            },
                        ]
                    }
                } else {
                    let tail = p - r;
                    let s_r = affine_pow_const(s0, mul, add, modulus, r);
                    if tail <= 64 {
                        let sub_tail = eval_mod_linear_sum_small(s_r, mul, add, modulus, tail);
                        vec![IrInst::ConstInt {
                            dst,
                            value: (q + 1).wrapping_mul(cycle_sum).wrapping_sub(sub_tail),
                        }]
                    } else {
                        let c_sr = fresh_vreg(func, IrType::Int);
                        let c_tail = fresh_vreg(func, IrType::Int);
                        let sub_sum = fresh_vreg(func, IrType::Int);
                        let c_full = fresh_vreg(func, IrType::Int);
                        handled_dsts.insert(sub_sum);
                        vec![
                            IrInst::ConstInt {
                                dst: c_sr,
                                value: s_r,
                            },
                            IrInst::ConstInt {
                                dst: c_tail,
                                value: tail,
                            },
                            IrInst::ModLinearSum {
                                dst: sub_sum,
                                init: c_sr,
                                mul,
                                add,
                                modulus,
                                steps: c_tail,
                            },
                            IrInst::ConstInt {
                                dst: c_full,
                                value: (q + 1).wrapping_mul(cycle_sum),
                            },
                            IrInst::BinOp {
                                dst,
                                op: IrBinOp::Sub,
                                lhs: c_full,
                                rhs: sub_sum,
                            },
                        ]
                    }
                }
            };
            func.blocks[b_idx]
                .insts
                .splice(i_idx..=i_idx, replacement);
            report.constants_folded += 1;
            changed = true;
            continue;
        }

        // Fast path B: runtime period reduction + half-period reflection.
        let mut next_bb = func.blocks.iter().map(|b| b.id.0).max().unwrap_or(0) + 1;
        let mut alloc_bb = || {
            let id = BlockId(next_bb);
            next_bb += 1;
            id
        };

        let direct_bb = alloc_bb();
        let period_bb = alloc_bb();
        let fix_bb = info.fixed_point.map(|_| alloc_bb());
        let reduce_bb = alloc_bb();
        let fwd_bb = alloc_bb();
        let rev_init_bb = alloc_bb();
        let rev_pow_h = alloc_bb();
        let rev_pow_b = alloc_bb();
        let rev_done_bb = alloc_bb();
        let cont_bb = alloc_bb();

        let sum_slot = fresh_slot(func, "__modper_sum".into(), IrType::Int);
        let q_slot = fresh_slot(func, "__modper_q".into(), IrType::Int);
        let r_slot = fresh_slot(func, "__modper_r".into(), IrType::Int);
        let e_slot = fresh_slot(func, "__modper_e".into(), IrType::Int);
        let a_slot = fresh_slot(func, "__modper_a".into(), IrType::Int);
        let b_slot = fresh_slot(func, "__modper_b".into(), IrType::Int);
        let s_slot = fresh_slot(func, "__modper_s".into(), IrType::Int);

        let tail_insts: Vec<IrInst> = func.blocks[b_idx].insts.split_off(i_idx + 1);
        func.blocks[b_idx].insts.pop(); // remove original ModLinearSum
        let orig_term = std::mem::replace(
            &mut func.blocks[b_idx].term,
            IrTerminator::Jump(cont_bb),
        );

        // Current block: if steps <= P / 2 -> direct_bb else -> period_bb
        let c_half0 = fresh_vreg(func, IrType::Int);
        let is_small = fresh_vreg(func, IrType::Bool);
        func.blocks[b_idx].insts.push(IrInst::ConstInt {
            dst: c_half0,
            value: half_p,
        });
        func.blocks[b_idx].insts.push(IrInst::BinOp {
            dst: is_small,
            op: IrBinOp::Lte,
            lhs: steps,
            rhs: c_half0,
        });
        func.blocks[b_idx].term = IrTerminator::Branch {
            cond: is_small,
            then_bb: direct_bb,
            else_bb: period_bb,
        };

        // direct_bb: steps <= P / 2, call ModLinearSum directly.
        let direct_res = fresh_vreg(func, IrType::Int);
        handled_dsts.insert(direct_res);
        func.blocks.push(IrBlock {
            id: direct_bb,
            label: format!("modper_dir_{}", direct_bb.0),
            insts: vec![
                IrInst::ModLinearSum {
                    dst: direct_res,
                    init,
                    mul,
                    add,
                    modulus,
                    steps,
                },
                IrInst::StoreSlot {
                    slot: sum_slot,
                    val: direct_res,
                },
            ],
            term: IrTerminator::Jump(cont_bb),
        });

        // period_bb: optional fixed-point check.
        if let (Some(s_fix), Some(fbb)) = (info.fixed_point, fix_bb) {
            let c_fix = fresh_vreg(func, IrType::Int);
            let is_fix = fresh_vreg(func, IrType::Bool);
            func.blocks.push(IrBlock {
                id: period_bb,
                label: format!("modper_chk_{}", period_bb.0),
                insts: vec![
                    IrInst::ConstInt {
                        dst: c_fix,
                        value: s_fix,
                    },
                    IrInst::BinOp {
                        dst: is_fix,
                        op: IrBinOp::Eq,
                        lhs: init,
                        rhs: c_fix,
                    },
                ],
                term: IrTerminator::Branch {
                    cond: is_fix,
                    then_bb: fbb,
                    else_bb: reduce_bb,
                },
            });
            let c_fix2 = fresh_vreg(func, IrType::Int);
            let fix_sum = fresh_vreg(func, IrType::Int);
            func.blocks.push(IrBlock {
                id: fbb,
                label: format!("modper_fix_{}", fbb.0),
                insts: vec![
                    IrInst::ConstInt {
                        dst: c_fix2,
                        value: s_fix,
                    },
                    IrInst::BinOp {
                        dst: fix_sum,
                        op: IrBinOp::Mul,
                        lhs: steps,
                        rhs: c_fix2,
                    },
                    IrInst::StoreSlot {
                        slot: sum_slot,
                        val: fix_sum,
                    },
                ],
                term: IrTerminator::Jump(cont_bb),
            });
        } else {
            func.blocks.push(IrBlock {
                id: period_bb,
                label: format!("modper_chk_{}", period_bb.0),
                insts: Vec::new(),
                term: IrTerminator::Jump(reduce_bb),
            });
        }

        // reduce_bb: q = steps / P; r = steps % P; branch r <= P/2 ? fwd_bb : rev_init_bb
        let c_p = fresh_vreg(func, IrType::Int);
        let q_v = fresh_vreg(func, IrType::Int);
        let r_v = fresh_vreg(func, IrType::Int);
        let c_half1 = fresh_vreg(func, IrType::Int);
        let r_le_half = fresh_vreg(func, IrType::Bool);
        func.blocks.push(IrBlock {
            id: reduce_bb,
            label: format!("modper_red_{}", reduce_bb.0),
            insts: vec![
                IrInst::ConstInt { dst: c_p, value: p },
                IrInst::BinOp {
                    dst: q_v,
                    op: IrBinOp::Div,
                    lhs: steps,
                    rhs: c_p,
                },
                IrInst::BinOp {
                    dst: r_v,
                    op: IrBinOp::Mod,
                    lhs: steps,
                    rhs: c_p,
                },
                IrInst::StoreSlot {
                    slot: q_slot,
                    val: q_v,
                },
                IrInst::StoreSlot {
                    slot: r_slot,
                    val: r_v,
                },
                IrInst::ConstInt {
                    dst: c_half1,
                    value: half_p,
                },
                IrInst::BinOp {
                    dst: r_le_half,
                    op: IrBinOp::Lte,
                    lhs: r_v,
                    rhs: c_half1,
                },
            ],
            term: IrTerminator::Branch {
                cond: r_le_half,
                then_bb: fwd_bb,
                else_bb: rev_init_bb,
            },
        });

        // fwd_bb: sum = q * cycle_sum + ModLinearSum(init, r)
        let q_f = fresh_vreg(func, IrType::Int);
        let r_f = fresh_vreg(func, IrType::Int);
        let c_csum_f = fresh_vreg(func, IrType::Int);
        let full_f = fresh_vreg(func, IrType::Int);
        let tail_f = fresh_vreg(func, IrType::Int);
        let total_f = fresh_vreg(func, IrType::Int);
        handled_dsts.insert(tail_f);
        func.blocks.push(IrBlock {
            id: fwd_bb,
            label: format!("modper_fwd_{}", fwd_bb.0),
            insts: vec![
                IrInst::LoadSlot {
                    dst: q_f,
                    slot: q_slot,
                },
                IrInst::LoadSlot {
                    dst: r_f,
                    slot: r_slot,
                },
                IrInst::ConstInt {
                    dst: c_csum_f,
                    value: cycle_sum,
                },
                IrInst::BinOp {
                    dst: full_f,
                    op: IrBinOp::Mul,
                    lhs: q_f,
                    rhs: c_csum_f,
                },
                IrInst::ModLinearSum {
                    dst: tail_f,
                    init,
                    mul,
                    add,
                    modulus,
                    steps: r_f,
                },
                IrInst::BinOp {
                    dst: total_f,
                    op: IrBinOp::Add,
                    lhs: full_f,
                    rhs: tail_f,
                },
                IrInst::StoreSlot {
                    slot: sum_slot,
                    val: total_f,
                },
            ],
            term: IrTerminator::Jump(cont_bb),
        });

        // rev_init_bb: initialize affine-pow slots to compute s_r = f^r(init)
        let r_ri = fresh_vreg(func, IrType::Int);
        let ca = fresh_vreg(func, IrType::Int);
        let cb = fresh_vreg(func, IrType::Int);
        func.blocks.push(IrBlock {
            id: rev_init_bb,
            label: format!("modper_ri_{}", rev_init_bb.0),
            insts: vec![
                IrInst::LoadSlot {
                    dst: r_ri,
                    slot: r_slot,
                },
                IrInst::ConstInt {
                    dst: ca,
                    value: mul,
                },
                IrInst::ConstInt {
                    dst: cb,
                    value: add,
                },
                IrInst::StoreSlot {
                    slot: e_slot,
                    val: r_ri,
                },
                IrInst::StoreSlot {
                    slot: a_slot,
                    val: ca,
                },
                IrInst::StoreSlot {
                    slot: b_slot,
                    val: cb,
                },
                IrInst::StoreSlot {
                    slot: s_slot,
                    val: init,
                },
            ],
            term: IrTerminator::Jump(rev_pow_h),
        });

        // rev_pow_h / rev_pow_b: branchless O(log r) modular affine exponentiation
        let cur_e = fresh_vreg(func, IrType::Int);
        let z0 = fresh_vreg(func, IrType::Int);
        let e_pos = fresh_vreg(func, IrType::Bool);
        func.blocks.push(IrBlock {
            id: rev_pow_h,
            label: format!("modper_ph_{}", rev_pow_h.0),
            insts: vec![
                IrInst::LoadSlot {
                    dst: cur_e,
                    slot: e_slot,
                },
                IrInst::ConstInt { dst: z0, value: 0 },
                IrInst::BinOp {
                    dst: e_pos,
                    op: IrBinOp::Gt,
                    lhs: cur_e,
                    rhs: z0,
                },
            ],
            term: IrTerminator::Branch {
                cond: e_pos,
                then_bb: rev_pow_b,
                else_bb: rev_done_bb,
            },
        });

        let eb = fresh_vreg(func, IrType::Int);
        let ab = fresh_vreg(func, IrType::Int);
        let bb = fresh_vreg(func, IrType::Int);
        let sb = fresh_vreg(func, IrType::Int);
        let c2 = fresh_vreg(func, IrType::Int);
        let cm = fresh_vreg(func, IrType::Int);
        let z1 = fresh_vreg(func, IrType::Int);
        let bit = fresh_vreg(func, IrType::Int);
        let is_odd = fresh_vreg(func, IrType::Bool);
        let sa = fresh_vreg(func, IrType::Int);
        let sab = fresh_vreg(func, IrType::Int);
        let s_step = fresh_vreg(func, IrType::Int);
        let s_next = fresh_vreg(func, IrType::Int);
        let ab_mul = fresh_vreg(func, IrType::Int);
        let ab_add = fresh_vreg(func, IrType::Int);
        let b_next = fresh_vreg(func, IrType::Int);
        let aa = fresh_vreg(func, IrType::Int);
        let a_next = fresh_vreg(func, IrType::Int);
        let e_next = fresh_vreg(func, IrType::Int);
        func.blocks.push(IrBlock {
            id: rev_pow_b,
            label: format!("modper_pb_{}", rev_pow_b.0),
            insts: vec![
                IrInst::LoadSlot {
                    dst: eb,
                    slot: e_slot,
                },
                IrInst::LoadSlot {
                    dst: ab,
                    slot: a_slot,
                },
                IrInst::LoadSlot {
                    dst: bb,
                    slot: b_slot,
                },
                IrInst::LoadSlot {
                    dst: sb,
                    slot: s_slot,
                },
                IrInst::ConstInt { dst: c2, value: 2 },
                IrInst::ConstInt {
                    dst: cm,
                    value: modulus,
                },
                IrInst::ConstInt { dst: z1, value: 0 },
                IrInst::BinOp {
                    dst: bit,
                    op: IrBinOp::Mod,
                    lhs: eb,
                    rhs: c2,
                },
                IrInst::BinOp {
                    dst: is_odd,
                    op: IrBinOp::Neq,
                    lhs: bit,
                    rhs: z1,
                },
                IrInst::BinOp {
                    dst: sa,
                    op: IrBinOp::Mul,
                    lhs: sb,
                    rhs: ab,
                },
                IrInst::BinOp {
                    dst: sab,
                    op: IrBinOp::Add,
                    lhs: sa,
                    rhs: bb,
                },
                IrInst::BinOp {
                    dst: s_step,
                    op: IrBinOp::Mod,
                    lhs: sab,
                    rhs: cm,
                },
                IrInst::Select {
                    dst: s_next,
                    cond: is_odd,
                    then_val: s_step,
                    else_val: sb,
                },
                IrInst::StoreSlot {
                    slot: s_slot,
                    val: s_next,
                },
                IrInst::BinOp {
                    dst: ab_mul,
                    op: IrBinOp::Mul,
                    lhs: ab,
                    rhs: bb,
                },
                IrInst::BinOp {
                    dst: ab_add,
                    op: IrBinOp::Add,
                    lhs: ab_mul,
                    rhs: bb,
                },
                IrInst::BinOp {
                    dst: b_next,
                    op: IrBinOp::Mod,
                    lhs: ab_add,
                    rhs: cm,
                },
                IrInst::BinOp {
                    dst: aa,
                    op: IrBinOp::Mul,
                    lhs: ab,
                    rhs: ab,
                },
                IrInst::BinOp {
                    dst: a_next,
                    op: IrBinOp::Mod,
                    lhs: aa,
                    rhs: cm,
                },
                IrInst::BinOp {
                    dst: e_next,
                    op: IrBinOp::Div,
                    lhs: eb,
                    rhs: c2,
                },
                IrInst::StoreSlot {
                    slot: b_slot,
                    val: b_next,
                },
                IrInst::StoreSlot {
                    slot: a_slot,
                    val: a_next,
                },
                IrInst::StoreSlot {
                    slot: e_slot,
                    val: e_next,
                },
            ],
            term: IrTerminator::Jump(rev_pow_h),
        });

        // rev_done_bb: sum = (q + 1) * cycle_sum - ModLinearSum(s_r, P - r)
        let q_rd = fresh_vreg(func, IrType::Int);
        let r_rd = fresh_vreg(func, IrType::Int);
        let sr_rd = fresh_vreg(func, IrType::Int);
        let c1_rd = fresh_vreg(func, IrType::Int);
        let qp1_rd = fresh_vreg(func, IrType::Int);
        let c_csum_r = fresh_vreg(func, IrType::Int);
        let full_r = fresh_vreg(func, IrType::Int);
        let c_p_r = fresh_vreg(func, IrType::Int);
        let tail_steps = fresh_vreg(func, IrType::Int);
        let sub_sum = fresh_vreg(func, IrType::Int);
        let total_r = fresh_vreg(func, IrType::Int);
        handled_dsts.insert(sub_sum);
        func.blocks.push(IrBlock {
            id: rev_done_bb,
            label: format!("modper_rd_{}", rev_done_bb.0),
            insts: vec![
                IrInst::LoadSlot {
                    dst: q_rd,
                    slot: q_slot,
                },
                IrInst::LoadSlot {
                    dst: r_rd,
                    slot: r_slot,
                },
                IrInst::LoadSlot {
                    dst: sr_rd,
                    slot: s_slot,
                },
                IrInst::ConstInt {
                    dst: c1_rd,
                    value: 1,
                },
                IrInst::BinOp {
                    dst: qp1_rd,
                    op: IrBinOp::Add,
                    lhs: q_rd,
                    rhs: c1_rd,
                },
                IrInst::ConstInt {
                    dst: c_csum_r,
                    value: cycle_sum,
                },
                IrInst::BinOp {
                    dst: full_r,
                    op: IrBinOp::Mul,
                    lhs: qp1_rd,
                    rhs: c_csum_r,
                },
                IrInst::ConstInt {
                    dst: c_p_r,
                    value: p,
                },
                IrInst::BinOp {
                    dst: tail_steps,
                    op: IrBinOp::Sub,
                    lhs: c_p_r,
                    rhs: r_rd,
                },
                IrInst::ModLinearSum {
                    dst: sub_sum,
                    init: sr_rd,
                    mul,
                    add,
                    modulus,
                    steps: tail_steps,
                },
                IrInst::BinOp {
                    dst: total_r,
                    op: IrBinOp::Sub,
                    lhs: full_r,
                    rhs: sub_sum,
                },
                IrInst::StoreSlot {
                    slot: sum_slot,
                    val: total_r,
                },
            ],
            term: IrTerminator::Jump(cont_bb),
        });

        let mut cont_insts = Vec::with_capacity(tail_insts.len() + 1);
        cont_insts.push(IrInst::LoadSlot {
            dst,
            slot: sum_slot,
        });
        cont_insts.extend(tail_insts);
        func.blocks.push(IrBlock {
            id: cont_bb,
            label: format!("modper_cont_{}", cont_bb.0),
            insts: cont_insts,
            term: orig_term,
        });
        changed = true;
    }

    changed
}

/// Bounded compile-time evaluator for pure zero-argument scalar prefixes (such as accelerated
/// constant-input cyclic integer/float loops). Executes strictly pure instructions up to a hard
/// budget of 8,000 instructions; if execution cleanly reaches a returning exit block (`BlockId != 0`),
/// materializes the exact evaluated scalar constants directly in `BlockId(0)` so dead loop/probe
/// blocks are eliminated. Bails out with zero mutation on any trap, side effect, non-scalar state,
/// or budget exhaustion.
fn eval_pure_constant_prefix(func: &mut IrFunction, report: &mut OptimizationReport) -> bool {
    if !func.params.is_empty() || func.blocks.len() <= 1 || func.is_handler_thunk {
        return false;
    }
    let indices = block_indices(func);
    let Some(&entry_idx) = indices.get(&BlockId(0)) else {
        return false;
    };

    let mut vregs: Vec<Option<u64>> = vec![None; func.vreg_types.len()];
    let mut slots: Vec<Option<u64>> = vec![None; func.slots.len()];
    let mut cur_bb = BlockId(0);
    let mut steps = 0usize;
    let mut visited_blocks = 0usize;
    let mut seen_blocks: HashSet<BlockId> = HashSet::new();
    let mut took_loop_or_accel = false;
    const STEP_BUDGET: usize = 24_000;

    loop {
        let Some(&b_idx) = indices.get(&cur_bb) else {
            return false;
        };
        let block = &func.blocks[b_idx];
        visited_blocks += 1;
        if !seen_blocks.insert(cur_bb) {
            took_loop_or_accel = true;
        }

        if cur_bb != BlockId(0) && matches!(block.term, IrTerminator::Return(_)) {
            if !took_loop_or_accel {
                return false;
            }
            // Reached a returning exit block via a 100% pure prefix.
            let mut defined_in_exit: HashSet<VReg> = HashSet::new();
            let mut ext_vregs: Vec<VReg> = Vec::new();
            let mut ext_seen: HashSet<VReg> = HashSet::new();
            let mut needed_slots: Vec<SlotId> = Vec::new();
            let mut slot_seen: HashSet<SlotId> = HashSet::new();
            let mut stored_before_load: HashSet<SlotId> = HashSet::new();

            for inst in &block.insts {
                if let IrInst::LoadSlot { slot, .. } = *inst {
                    if !stored_before_load.contains(&slot) && slot_seen.insert(slot) {
                        needed_slots.push(slot);
                    }
                }
                let mut ok = true;
                let mut check_reg = |v: &VReg| {
                    if !defined_in_exit.contains(v) && ext_seen.insert(*v) {
                        if vregs.get(v.0 as usize).and_then(|x| *x).is_some()
                            && matches!(
                                func.vreg_types.get(v.0 as usize),
                                Some(IrType::Int | IrType::Float | IrType::Bool)
                            )
                        {
                            ext_vregs.push(*v);
                        } else {
                            ok = false;
                        }
                    }
                };
                match inst {
                    IrInst::ConstInt { .. }
                    | IrInst::ConstFloat { .. }
                    | IrInst::ConstBool { .. }
                    | IrInst::ConstStr { .. }
                    | IrInst::LoadSlot { .. }
                    | IrInst::ClockMs { .. }
                    | IrInst::Nop => {}
                    _ => {
                        let mut clone_inst = inst.clone();
                        operands(&mut clone_inst, |v| check_reg(v));
                    }
                }
                if !ok {
                    return false;
                }
                if let IrInst::StoreSlot { slot, .. } = *inst {
                    stored_before_load.insert(slot);
                }
                if let Some(d) = inst.dst() {
                    defined_in_exit.insert(d);
                }
            }
            if let IrTerminator::Return(Some(v)) = block.term {
                if !defined_in_exit.contains(&v) && ext_seen.insert(v) {
                    if vregs.get(v.0 as usize).and_then(|x| *x).is_some()
                        && matches!(
                            func.vreg_types.get(v.0 as usize),
                            Some(IrType::Int | IrType::Float | IrType::Bool)
                        )
                    {
                        ext_vregs.push(v);
                    } else {
                        return false;
                    }
                }
            }

            // Ensure every loaded slot has a known scalar value.
            let mut slot_inits: Vec<(SlotId, IrType, u64)> = Vec::new();
            for slot in needed_slots {
                let s_idx = slot.0 as usize;
                let ty = func.slots[s_idx].1;
                if !matches!(ty, IrType::Int | IrType::Float | IrType::Bool) {
                    return false;
                }
                let Some(val) = slots[s_idx] else {
                    return false;
                };
                slot_inits.push((slot, ty, val));
            }

            let exit_insts = func.blocks[b_idx].insts.clone();
            let exit_term = func.blocks[b_idx].term.clone();
            let mut new_entry_insts =
                Vec::with_capacity(slot_inits.len() * 2 + ext_vregs.len() + exit_insts.len());

            for v in ext_vregs {
                let bits = vregs[v.0 as usize].unwrap();
                match func.vreg_types[v.0 as usize] {
                    IrType::Int => new_entry_insts.push(IrInst::ConstInt {
                        dst: v,
                        value: bits as i64,
                    }),
                    IrType::Float => new_entry_insts.push(IrInst::ConstFloat { dst: v, bits }),
                    IrType::Bool => new_entry_insts.push(IrInst::ConstBool {
                        dst: v,
                        value: bits != 0,
                    }),
                    _ => return false,
                }
            }
            for (slot, ty, bits) in slot_inits {
                let tmp = fresh_vreg(func, ty);
                match ty {
                    IrType::Int => new_entry_insts.push(IrInst::ConstInt {
                        dst: tmp,
                        value: bits as i64,
                    }),
                    IrType::Float => new_entry_insts.push(IrInst::ConstFloat { dst: tmp, bits }),
                    IrType::Bool => new_entry_insts.push(IrInst::ConstBool {
                        dst: tmp,
                        value: bits != 0,
                    }),
                    _ => return false,
                }
                new_entry_insts.push(IrInst::StoreSlot { slot, val: tmp });
            }
            new_entry_insts.extend(exit_insts);

            func.blocks[entry_idx].insts = new_entry_insts;
            func.blocks[entry_idx].term = exit_term;
            report.constants_folded += 1;
            return visited_blocks > 1;
        }

        for inst in &block.insts {
            steps += 1;
            if steps > STEP_BUDGET {
                return false;
            }
            match *inst {
                IrInst::Nop => {}
                IrInst::ConstInt { dst, value } => vregs[dst.0 as usize] = Some(value as u64),
                IrInst::ConstFloat { dst, bits } => vregs[dst.0 as usize] = Some(bits),
                IrInst::ConstBool { dst, value } => {
                    vregs[dst.0 as usize] = Some(u64::from(value));
                }
                IrInst::Copy { dst, src }
                | IrInst::BitcastFloatToInt { dst, src }
                | IrInst::BitcastIntToFloat { dst, src } => {
                    let Some(v) = vregs[src.0 as usize] else {
                        return false;
                    };
                    vregs[dst.0 as usize] = Some(v);
                }
                IrInst::LoadSlot { dst, slot } => {
                    let Some(v) = slots[slot.0 as usize] else {
                        return false;
                    };
                    vregs[dst.0 as usize] = Some(v);
                }
                IrInst::StoreSlot { slot, val } => {
                    let Some(v) = vregs[val.0 as usize] else {
                        return false;
                    };
                    slots[slot.0 as usize] = Some(v);
                }
                IrInst::Select {
                    dst,
                    cond,
                    then_val,
                    else_val,
                } => {
                    let (Some(c), Some(t), Some(e)) = (
                        vregs[cond.0 as usize],
                        vregs[then_val.0 as usize],
                        vregs[else_val.0 as usize],
                    ) else {
                        return false;
                    };
                    vregs[dst.0 as usize] = Some(if c != 0 { t } else { e });
                }
                IrInst::UnaryOp { dst, op, src } => {
                    let Some(v) = vregs[src.0 as usize] else {
                        return false;
                    };
                    let ty = func.vreg_types[src.0 as usize];
                    let res = match op {
                        IrUnaryOp::Neg if ty == IrType::Float => v ^ (1u64 << 63),
                        IrUnaryOp::Neg => (v as i64).wrapping_neg() as u64,
                        IrUnaryOp::Not => u64::from(v == 0),
                    };
                    vregs[dst.0 as usize] = Some(res);
                }
                IrInst::BinOp { dst, op, lhs, rhs } => {
                    let (Some(a), Some(b)) = (vregs[lhs.0 as usize], vregs[rhs.0 as usize]) else {
                        return false;
                    };
                    let ty = func.vreg_types[lhs.0 as usize];
                    let res = if ty == IrType::Float {
                        let fa = f64::from_bits(a);
                        let fb = f64::from_bits(b);
                        match op {
                            IrBinOp::Add => (fa + fb).to_bits(),
                            IrBinOp::Sub => (fa - fb).to_bits(),
                            IrBinOp::Mul => (fa * fb).to_bits(),
                            IrBinOp::Div => (fa / fb).to_bits(),
                            IrBinOp::Eq => u64::from(fa == fb),
                            IrBinOp::Neq => u64::from(fa != fb),
                            IrBinOp::Lt => u64::from(fa < fb),
                            IrBinOp::Lte => u64::from(fa <= fb),
                            IrBinOp::Gt => u64::from(fa > fb),
                            IrBinOp::Gte => u64::from(fa >= fb),
                            _ => return false,
                        }
                    } else {
                        let ia = a as i64;
                        let ib = b as i64;
                        match op {
                            IrBinOp::Add => ia.wrapping_add(ib) as u64,
                            IrBinOp::Sub => ia.wrapping_sub(ib) as u64,
                            IrBinOp::Mul => ia.wrapping_mul(ib) as u64,
                            IrBinOp::Div => match ia.checked_div(ib) {
                                Some(q) => q as u64,
                                None => return false,
                            },
                            IrBinOp::Mod => {
                                if ib == 0 || (ia == i64::MIN && ib == -1) {
                                    return false;
                                }
                                ia.wrapping_rem(ib) as u64
                            }
                            IrBinOp::Eq => u64::from(ia == ib),
                            IrBinOp::Neq => u64::from(ia != ib),
                            IrBinOp::Lt => u64::from(ia < ib),
                            IrBinOp::Lte => u64::from(ia <= ib),
                            IrBinOp::Gt => u64::from(ia > ib),
                            IrBinOp::Gte => u64::from(ia >= ib),
                            IrBinOp::And if a <= 1 && b <= 1 => a & b,
                            IrBinOp::Or if a <= 1 && b <= 1 => a | b,
                            _ => return false,
                        }
                    };
                    vregs[dst.0 as usize] = Some(res);
                }
                IrInst::Clamp {
                    dst,
                    val,
                    low,
                    high,
                } => {
                    let (Some(v), Some(lo), Some(hi)) = (
                        vregs[val.0 as usize],
                        vregs[low.0 as usize],
                        vregs[high.0 as usize],
                    ) else {
                        return false;
                    };
                    vregs[dst.0 as usize] =
                        Some((v as i64).clamp(lo as i64, hi as i64) as u64);
                }
                IrInst::PercentRound {
                    dst,
                    val,
                    rate,
                    subtract,
                } => {
                    let (Some(v), Some(r)) = (vregs[val.0 as usize], vregs[rate.0 as usize]) else {
                        return false;
                    };
                    let factor = if subtract {
                        100 - i128::from(r as i64)
                    } else {
                        100 + i128::from(r as i64)
                    };
                    vregs[dst.0 as usize] =
                        Some(((i128::from(v as i64) * factor + 50).div_euclid(100) as i64) as u64);
                }
                IrInst::AssertNonZero { val, .. } => {
                    if !matches!(vregs[val.0 as usize], Some(v) if v != 0) {
                        return false;
                    }
                }
                IrInst::ModLinearSum {
                    dst,
                    init,
                    mul,
                    add,
                    modulus,
                    steps: st,
                } => {
                    let (Some(s0), Some(n)) = (vregs[init.0 as usize], vregs[st.0 as usize]) else {
                        return false;
                    };
                    let s0 = s0 as i64;
                    let n = n as i64;
                    if modulus < 2 || !(0..modulus).contains(&s0) || !(0..=64).contains(&n) {
                        return false;
                    }
                    vregs[dst.0 as usize] =
                        Some(eval_mod_linear_sum_small(s0, mul, add, modulus, n) as u64);
                    took_loop_or_accel = true;
                }
                _ => return false,
            }
        }

        cur_bb = match block.term {
            IrTerminator::Jump(next) => next,
            IrTerminator::Branch {
                cond,
                then_bb,
                else_bb,
            } => {
                let Some(c) = vregs[cond.0 as usize] else {
                    return false;
                };
                if c != 0 { then_bb } else { else_bb }
            }
            IrTerminator::Return(_) | IrTerminator::Trap(_) => return false,
        };
    }
}

#[derive(Clone, Copy)]
enum ConstReturnVal {
    Int(i64),
    Float(u64),
    Bool(bool),
    Str(u32),
}

fn single_block_const_return(func: &IrFunction) -> Option<ConstReturnVal> {
    if !func.params.is_empty() || func.is_handler_thunk || func.blocks.len() != 1 {
        return None;
    }
    let block = &func.blocks[0];
    let IrTerminator::Return(Some(ret_v)) = block.term else {
        return None;
    };
    let mut vals: HashMap<VReg, ConstReturnVal> = HashMap::new();
    for inst in &block.insts {
        match *inst {
            IrInst::Nop => {}
            IrInst::ConstInt { dst, value } => {
                vals.insert(dst, ConstReturnVal::Int(value));
            }
            IrInst::ConstFloat { dst, bits } => {
                vals.insert(dst, ConstReturnVal::Float(bits));
            }
            IrInst::ConstBool { dst, value } => {
                vals.insert(dst, ConstReturnVal::Bool(value));
            }
            IrInst::ConstStr { dst, str_id } => {
                vals.insert(dst, ConstReturnVal::Str(str_id));
            }
            IrInst::Copy { dst, src } => {
                let v = *vals.get(&src)?;
                vals.insert(dst, v);
            }
            _ => return None,
        }
    }
    vals.get(&ret_v).copied()
}

/// Replaces calls to zero-parameter functions that Phase 3 reduced to a single
/// pure constant return with the constant directly.
fn fold_const_return_calls(program: &mut IrProgram, report: &mut OptimizationReport) {
    for _ in 0..3 {
        let const_fns: HashMap<FuncId, ConstReturnVal> = program
            .functions
            .iter()
            .filter_map(|f| Some((f.id, single_block_const_return(f)?)))
            .collect();
        if const_fns.is_empty() {
            break;
        }
        let mut any_changed = false;
        for func in &mut program.functions {
            let mut func_changed = false;
            for block in &mut func.blocks {
                for inst in &mut block.insts {
                    if let IrInst::Call {
                        dst: Some(dst),
                        func: callee,
                        args,
                    } = inst
                        && args.is_empty()
                        && let Some(&val) = const_fns.get(callee)
                    {
                        let d = *dst;
                        *inst = match val {
                            ConstReturnVal::Int(value) => IrInst::ConstInt { dst: d, value },
                            ConstReturnVal::Float(bits) => IrInst::ConstFloat { dst: d, bits },
                            ConstReturnVal::Bool(value) => IrInst::ConstBool { dst: d, value },
                            ConstReturnVal::Str(str_id) => IrInst::ConstStr { dst: d, str_id },
                        };
                        report.constants_folded += 1;
                        func_changed = true;
                    }
                }
            }
            if func_changed {
                any_changed = true;
                for block in &mut func.blocks {
                    simplify(&func.name, &func.vreg_types, block, report);
                }
                remove_dead_code(func, report);
            }
        }
        if !any_changed {
            break;
        }
    }
}

/// Folds `IntToStr(ConstInt)`, `BoolToStr(ConstBool)`, and `StrConcat(ConstStr, ConstStr)`
/// into interned `ConstStr` values across the whole program, letting constant-output
/// programs drop `int_to_str`, `str_concat`, and heap allocation helpers across all targets.
/// When another non-constant `IntToStr` already requires the runtime integer formatter,
/// bare `IntToStr(ConstInt)` values fed exclusively to `Print` remain fused so backends do
/// not pay for an extra data section.
fn fold_const_str_ops(program: &mut IrProgram, report: &mut OptimizationReport) {
    const MAX_FOLDED_STR_BYTES: usize = 4096;

    // Check if any function in the program still requires a runtime `IntToStr`.
    let mut program_needs_runtime_int_to_str = false;
    for func in &program.functions {
        let mut const_ints: HashSet<VReg> = HashSet::new();
        let mut def_counts: HashMap<VReg, usize> = HashMap::new();
        for &p in &func.param_vregs {
            *def_counts.entry(p).or_insert(0) += 1;
        }
        for block in &func.blocks {
            for inst in &block.insts {
                if let Some(d) = inst.dst() {
                    *def_counts.entry(d).or_insert(0) += 1;
                }
                if let IrInst::ConstInt { dst, .. } = *inst {
                    const_ints.insert(dst);
                }
            }
        }
        for block in &func.blocks {
            for inst in &block.insts {
                if let IrInst::IntToStr { val, .. } = *inst
                    && !(def_counts.get(&val) == Some(&1) && const_ints.contains(&val))
                {
                    program_needs_runtime_int_to_str = true;
                    break;
                }
            }
            if program_needs_runtime_int_to_str {
                break;
            }
        }
        if program_needs_runtime_int_to_str {
            break;
        }
    }

    let mut intern: HashMap<String, u32> = program
        .strings
        .iter()
        .enumerate()
        .map(|(i, s)| (s.clone(), i as u32))
        .collect();

    for func in &mut program.functions {
        let mut folded_any = false;
        for _ in 0..16 {
            let mut const_ints: HashMap<VReg, i64> = HashMap::new();
            let mut const_bools: HashMap<VReg, bool> = HashMap::new();
            let mut const_strs: HashMap<VReg, u32> = HashMap::new();
            let mut def_counts: HashMap<VReg, usize> = HashMap::new();
            let mut used_outside_print: HashSet<VReg> = HashSet::new();
            for &p in &func.param_vregs {
                *def_counts.entry(p).or_insert(0) += 1;
            }
            for block in &func.blocks {
                for inst in &block.insts {
                    if let Some(d) = inst.dst() {
                        *def_counts.entry(d).or_insert(0) += 1;
                    }
                    match *inst {
                        IrInst::ConstInt { dst, value } => {
                            const_ints.insert(dst, value);
                        }
                        IrInst::ConstBool { dst, value } => {
                            const_bools.insert(dst, value);
                        }
                        IrInst::ConstStr { dst, str_id } => {
                            const_strs.insert(dst, str_id);
                        }
                        IrInst::Print { .. } => {}
                        _ => {
                            let mut cloned = inst.clone();
                            operands(&mut cloned, |v| {
                                used_outside_print.insert(*v);
                            });
                        }
                    }
                }
                let mut cloned_term = block.term.clone();
                if let Some(v) = term_operand(&mut cloned_term) {
                    used_outside_print.insert(*v);
                }
            }
            let mut round_changed = false;
            for block in &mut func.blocks {
                for inst in &mut block.insts {
                    match *inst {
                        IrInst::IntToStr { dst, val }
                            if def_counts.get(&val) == Some(&1)
                                && (!program_needs_runtime_int_to_str
                                    || used_outside_print.contains(&dst)) =>
                        {
                            if let Some(&value) = const_ints.get(&val) {
                                let text = value.to_string();
                                let str_id = *intern.entry(text.clone()).or_insert_with(|| {
                                    let id = program.strings.len() as u32;
                                    program.strings.push(text);
                                    id
                                });
                                *inst = IrInst::ConstStr { dst, str_id };
                                report.constants_folded += 1;
                                round_changed = true;
                            }
                        }
                        IrInst::BoolToStr { dst, val }
                            if def_counts.get(&val) == Some(&1) =>
                        {
                            if let Some(&value) = const_bools.get(&val) {
                                let text = if value { "true" } else { "false" }.to_string();
                                let str_id = *intern.entry(text.clone()).or_insert_with(|| {
                                    let id = program.strings.len() as u32;
                                    program.strings.push(text);
                                    id
                                });
                                *inst = IrInst::ConstStr { dst, str_id };
                                report.constants_folded += 1;
                                round_changed = true;
                            }
                        }
                        IrInst::StrConcat { dst, lhs, rhs }
                            if def_counts.get(&lhs) == Some(&1)
                                && def_counts.get(&rhs) == Some(&1) =>
                        {
                            if let (Some(&lid), Some(&rid)) =
                                (const_strs.get(&lhs), const_strs.get(&rhs))
                            {
                                let a = &program.strings[lid as usize];
                                let b = &program.strings[rid as usize];
                                if a.len() + b.len() <= MAX_FOLDED_STR_BYTES {
                                    let mut text = String::with_capacity(a.len() + b.len());
                                    text.push_str(a);
                                    text.push_str(b);
                                    let str_id = *intern.entry(text.clone()).or_insert_with(|| {
                                        let id = program.strings.len() as u32;
                                        program.strings.push(text);
                                        id
                                    });
                                    *inst = IrInst::ConstStr { dst, str_id };
                                    report.constants_folded += 1;
                                    round_changed = true;
                                }
                            }
                        }
                        IrInst::StrContains {
                            dst,
                            haystack,
                            needle,
                        } if def_counts.get(&haystack) == Some(&1)
                            && def_counts.get(&needle) == Some(&1) =>
                        {
                            if let (Some(&hid), Some(&nid)) =
                                (const_strs.get(&haystack), const_strs.get(&needle))
                            {
                                let found = program.strings[hid as usize]
                                    .contains(program.strings[nid as usize].as_str());
                                *inst = IrInst::ConstBool { dst, value: found };
                                report.constants_folded += 1;
                                round_changed = true;
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !round_changed {
                break;
            }
            folded_any = true;
        }
        if folded_any {
            remove_dead_code(func, report);
        }
    }
}

/// Pass A: Pure-IR Brent cycle acceleration for single-block counted loops whose
/// autonomous state `S` updates independently of `i` and wrapping `i64` accumulators `A`.
fn accelerate_autonomous_cycles(func: &mut IrFunction, report: &mut OptimizationReport) {
    let mut seen_headers = HashSet::new();
    for _ in 0..8 {
        let Some(plan) = analyze_autonomous_cycle_loop(func, &seen_headers, false) else {
            break;
        };
        seen_headers.insert(plan.header_id);
        emit_autonomous_int_cycle(func, &plan);
        report.cyclic_loops_accelerated += 1;
    }
}

fn emit_autonomous_int_cycle(func: &mut IrFunction, plan: &AutonomousLoopPlan) {
    const MAX_CYCLE_POWER: i64 = 4096;

    let orig_body_blocks: Vec<IrBlock> = plan
        .body_indices
        .iter()
        .map(|&bi| func.blocks[bi].clone())
        .collect();
    let orig_vreg_types = func.vreg_types.clone();

    let mut next_bid = func.blocks.iter().map(|b| b.id.0).max().unwrap_or(0) + 1;
    let mut alloc_bb = || {
        let id = BlockId(next_bid);
        next_bid += 1;
        id
    };

    let brent_check_id = alloc_bb();
    let brent_power_id = alloc_bb();
    let brent_after_step_id = alloc_bb();
    let brent_adv_id = alloc_bb();
    let brent_reset_id = alloc_bb();
    let brent_skip_id = alloc_bb();
    let brent_do_skip_id = alloc_bb();
    let tail_pre_id = alloc_bb();
    let (brent_body_entry_id, brent_body_blocks, _) = clone_body_region(
        func,
        &orig_body_blocks,
        plan.latch_id,
        brent_after_step_id,
        &mut alloc_bb,
        &orig_vreg_types,
        "cyc_b",
    );

    let power_slot = fresh_slot(func, "__cyc_power".into(), IrType::Int);
    let lam_slot = fresh_slot(func, "__cyc_lam".into(), IrType::Int);
    let anchor_s: Vec<SlotId> = plan
        .state_slots
        .iter()
        .enumerate()
        .map(|(k, s)| {
            let ty = func.slots[s.0 as usize].1;
            fresh_slot(func, format!("__cyc_anc_s{k}"), ty)
        })
        .collect();
    let anchor_a: Vec<SlotId> = plan
        .int_acc_slots
        .iter()
        .enumerate()
        .map(|(k, _)| fresh_slot(func, format!("__cyc_anc_a{k}"), IrType::Int))
        .collect();

    // Initialize Brent state at the end of `preheader`.
    let mut pre_init = Vec::new();
    let c1 = fresh_vreg(func, IrType::Int);
    let c0 = fresh_vreg(func, IrType::Int);
    pre_init.push(IrInst::ConstInt { dst: c1, value: 1 });
    pre_init.push(IrInst::StoreSlot {
        slot: power_slot,
        val: c1,
    });
    pre_init.push(IrInst::ConstInt { dst: c0, value: 0 });
    pre_init.push(IrInst::StoreSlot {
        slot: lam_slot,
        val: c0,
    });
    for (&s, &a) in plan.state_slots.iter().zip(&anchor_s) {
        let ty = func.slots[s.0 as usize].1;
        let v = fresh_vreg(func, ty);
        pre_init.push(IrInst::LoadSlot { dst: v, slot: s });
        pre_init.push(IrInst::StoreSlot { slot: a, val: v });
    }
    for (&acc, &anc) in plan.int_acc_slots.iter().zip(&anchor_a) {
        let v = fresh_vreg(func, IrType::Int);
        pre_init.push(IrInst::LoadSlot { dst: v, slot: acc });
        pre_init.push(IrInst::StoreSlot { slot: anc, val: v });
    }
    func.blocks[plan.preheader_idx].insts.extend(pre_init);
    func.blocks[plan.preheader_idx].term = IrTerminator::Jump(brent_check_id);

    // brent_check: if i < limit -> brent_power else -> exit_bb
    let mut chk_insts = Vec::new();
    let cur_i = fresh_vreg(func, IrType::Int);
    chk_insts.push(IrInst::LoadSlot {
        dst: cur_i,
        slot: plan.counter_slot,
    });
    let lim = emit_limit_vreg(func, &mut chk_insts, plan.limit_vreg, plan.limit_const);
    let cond_lt = fresh_vreg(func, IrType::Bool);
    chk_insts.push(IrInst::BinOp {
        dst: cond_lt,
        op: IrBinOp::Lt,
        lhs: cur_i,
        rhs: lim,
    });

    // brent_power: if power <= MAX_CYCLE_POWER -> brent_step else -> tail_preheader
    let mut pow_insts = Vec::new();
    let cur_pow = fresh_vreg(func, IrType::Int);
    let max_pow = fresh_vreg(func, IrType::Int);
    let cond_pow = fresh_vreg(func, IrType::Bool);
    pow_insts.push(IrInst::LoadSlot {
        dst: cur_pow,
        slot: power_slot,
    });
    pow_insts.push(IrInst::ConstInt {
        dst: max_pow,
        value: MAX_CYCLE_POWER,
    });
    pow_insts.push(IrInst::BinOp {
        dst: cond_pow,
        op: IrBinOp::Lte,
        lhs: cur_pow,
        rhs: max_pow,
    });

    // brent_after_step: lam += 1, test S == anchor_s
    let mut step_insts = Vec::new();
    let lam0 = fresh_vreg(func, IrType::Int);
    let one = fresh_vreg(func, IrType::Int);
    let lam1 = fresh_vreg(func, IrType::Int);
    step_insts.push(IrInst::LoadSlot {
        dst: lam0,
        slot: lam_slot,
    });
    step_insts.push(IrInst::ConstInt { dst: one, value: 1 });
    step_insts.push(IrInst::BinOp {
        dst: lam1,
        op: IrBinOp::Add,
        lhs: lam0,
        rhs: one,
    });
    step_insts.push(IrInst::StoreSlot {
        slot: lam_slot,
        val: lam1,
    });
    let matched = emit_state_match(func, &mut step_insts, &plan.state_slots, &anchor_s);

    // brent_adv: if lam == power -> brent_reset else -> brent_check
    let mut adv_insts = Vec::new();
    let cur_l = fresh_vreg(func, IrType::Int);
    let cur_p = fresh_vreg(func, IrType::Int);
    let eq_lp = fresh_vreg(func, IrType::Bool);
    adv_insts.push(IrInst::LoadSlot {
        dst: cur_l,
        slot: lam_slot,
    });
    adv_insts.push(IrInst::LoadSlot {
        dst: cur_p,
        slot: power_slot,
    });
    adv_insts.push(IrInst::BinOp {
        dst: eq_lp,
        op: IrBinOp::Eq,
        lhs: cur_l,
        rhs: cur_p,
    });

    // brent_reset: anchor = S,A; power *= 2; lam = 0; jump brent_check
    let mut rst_insts = Vec::new();
    for (&s, &a) in plan.state_slots.iter().zip(&anchor_s) {
        let ty = func.slots[s.0 as usize].1;
        let v = fresh_vreg(func, ty);
        rst_insts.push(IrInst::LoadSlot { dst: v, slot: s });
        rst_insts.push(IrInst::StoreSlot { slot: a, val: v });
    }
    for (&acc, &anc) in plan.int_acc_slots.iter().zip(&anchor_a) {
        let v = fresh_vreg(func, IrType::Int);
        rst_insts.push(IrInst::LoadSlot { dst: v, slot: acc });
        rst_insts.push(IrInst::StoreSlot { slot: anc, val: v });
    }
    let p_old = fresh_vreg(func, IrType::Int);
    let p_new = fresh_vreg(func, IrType::Int);
    let z0 = fresh_vreg(func, IrType::Int);
    rst_insts.push(IrInst::LoadSlot {
        dst: p_old,
        slot: power_slot,
    });
    rst_insts.push(IrInst::BinOp {
        dst: p_new,
        op: IrBinOp::Add,
        lhs: p_old,
        rhs: p_old,
    });
    rst_insts.push(IrInst::StoreSlot {
        slot: power_slot,
        val: p_new,
    });
    rst_insts.push(IrInst::ConstInt { dst: z0, value: 0 });
    rst_insts.push(IrInst::StoreSlot {
        slot: lam_slot,
        val: z0,
    });

    // brent_skip: check i < limit && (limit - i) > 0 before dividing (overflow-safe!)
    let mut skip_chk = Vec::new();
    let si = fresh_vreg(func, IrType::Int);
    skip_chk.push(IrInst::LoadSlot {
        dst: si,
        slot: plan.counter_slot,
    });
    let slim = emit_limit_vreg(func, &mut skip_chk, plan.limit_vreg, plan.limit_const);
    let still_lt = fresh_vreg(func, IrType::Bool);
    skip_chk.push(IrInst::BinOp {
        dst: still_lt,
        op: IrBinOp::Lt,
        lhs: si,
        rhs: slim,
    });
    let rem = fresh_vreg(func, IrType::Int);
    skip_chk.push(IrInst::BinOp {
        dst: rem,
        op: IrBinOp::Sub,
        lhs: slim,
        rhs: si,
    });
    let zero_r = fresh_vreg(func, IrType::Int);
    skip_chk.push(IrInst::ConstInt {
        dst: zero_r,
        value: 0,
    });
    let rem_pos = fresh_vreg(func, IrType::Bool);
    skip_chk.push(IrInst::BinOp {
        dst: rem_pos,
        op: IrBinOp::Gt,
        lhs: rem,
        rhs: zero_r,
    });
    let can_skip = fresh_vreg(func, IrType::Bool);
    skip_chk.push(IrInst::BinOp {
        dst: can_skip,
        op: IrBinOp::And,
        lhs: still_lt,
        rhs: rem_pos,
    });

    // brent_do_skip: q = rem / lam; i += q * lam; A += q * (A - anchor_a)
    let mut do_skip = Vec::new();
    let lam_val = fresh_vreg(func, IrType::Int);
    do_skip.push(IrInst::LoadSlot {
        dst: lam_val,
        slot: lam_slot,
    });
    let q = fresh_vreg(func, IrType::Int);
    do_skip.push(IrInst::BinOp {
        dst: q,
        op: IrBinOp::Div,
        lhs: rem,
        rhs: lam_val,
    });
    let step_skip = fresh_vreg(func, IrType::Int);
    do_skip.push(IrInst::BinOp {
        dst: step_skip,
        op: IrBinOp::Mul,
        lhs: q,
        rhs: lam_val,
    });
    let i_new = fresh_vreg(func, IrType::Int);
    do_skip.push(IrInst::BinOp {
        dst: i_new,
        op: IrBinOp::Add,
        lhs: si,
        rhs: step_skip,
    });
    do_skip.push(IrInst::StoreSlot {
        slot: plan.counter_slot,
        val: i_new,
    });
    for (&acc, &anc) in plan.int_acc_slots.iter().zip(&anchor_a) {
        let cur_a = fresh_vreg(func, IrType::Int);
        let anc_a = fresh_vreg(func, IrType::Int);
        let delta = fresh_vreg(func, IrType::Int);
        let prod = fresh_vreg(func, IrType::Int);
        let next_a = fresh_vreg(func, IrType::Int);
        do_skip.push(IrInst::LoadSlot {
            dst: cur_a,
            slot: acc,
        });
        do_skip.push(IrInst::LoadSlot {
            dst: anc_a,
            slot: anc,
        });
        do_skip.push(IrInst::BinOp {
            dst: delta,
            op: IrBinOp::Sub,
            lhs: cur_a,
            rhs: anc_a,
        });
        do_skip.push(IrInst::BinOp {
            dst: prod,
            op: IrBinOp::Mul,
            lhs: q,
            rhs: delta,
        });
        do_skip.push(IrInst::BinOp {
            dst: next_a,
            op: IrBinOp::Add,
            lhs: cur_a,
            rhs: prod,
        });
        do_skip.push(IrInst::StoreSlot {
            slot: acc,
            val: next_a,
        });
    }

    let mut new_blocks = vec![
        IrBlock {
            id: brent_check_id,
            label: format!("cyc_check_{}", brent_check_id.0),
            insts: chk_insts,
            term: IrTerminator::Branch {
                cond: cond_lt,
                then_bb: brent_power_id,
                else_bb: plan.exit_bb,
            },
        },
        IrBlock {
            id: brent_power_id,
            label: format!("cyc_pow_{}", brent_power_id.0),
            insts: pow_insts,
            term: IrTerminator::Branch {
                cond: cond_pow,
                then_bb: brent_body_entry_id,
                else_bb: tail_pre_id,
            },
        },
    ];
    new_blocks.extend(brent_body_blocks);
    new_blocks.extend([
        IrBlock {
            id: brent_after_step_id,
            label: format!("cyc_step_{}", brent_after_step_id.0),
            insts: step_insts,
            term: IrTerminator::Branch {
                cond: matched,
                then_bb: brent_skip_id,
                else_bb: brent_adv_id,
            },
        },
        IrBlock {
            id: brent_adv_id,
            label: format!("cyc_adv_{}", brent_adv_id.0),
            insts: adv_insts,
            term: IrTerminator::Branch {
                cond: eq_lp,
                then_bb: brent_reset_id,
                else_bb: brent_check_id,
            },
        },
        IrBlock {
            id: brent_reset_id,
            label: format!("cyc_rst_{}", brent_reset_id.0),
            insts: rst_insts,
            term: IrTerminator::Jump(brent_check_id),
        },
        IrBlock {
            id: brent_skip_id,
            label: format!("cyc_skip_chk_{}", brent_skip_id.0),
            insts: skip_chk,
            term: IrTerminator::Branch {
                cond: can_skip,
                then_bb: brent_do_skip_id,
                else_bb: tail_pre_id,
            },
        },
        IrBlock {
            id: brent_do_skip_id,
            label: format!("cyc_do_skip_{}", brent_do_skip_id.0),
            insts: do_skip,
            term: IrTerminator::Jump(tail_pre_id),
        },
        IrBlock {
            id: tail_pre_id,
            label: format!("cyc_tail_pre_{}", tail_pre_id.0),
            insts: Vec::new(),
            term: IrTerminator::Jump(plan.header_id),
        },
    ]);
    for (offset, blk) in new_blocks.into_iter().enumerate() {
        func.blocks.insert(plan.header_idx + offset, blk);
    }
}

/// Pass B: Pure-IR bit-exact IEEE-754 binade-skipping acceleration for counted loops
/// with autonomous cyclic state `S` and a single float additive accumulator `acc`
/// (plus optional wrapping `i64` accumulators). Zero ULP error: all 64 IEEE-754 bits
/// match sequential scalar execution across normal binades, ties-to-even, stagnation,
/// signed/negative cycles, zero/subnormals, and mixed-sign fallbacks.
fn accelerate_cyclic_float_accumulators(func: &mut IrFunction, report: &mut OptimizationReport) {
    let mut seen_headers = HashSet::new();
    for _ in 0..8 {
        let Some(plan) = analyze_autonomous_cycle_loop(func, &seen_headers, true) else {
            break;
        };
        seen_headers.insert(plan.header_id);
        emit_cyclic_float_binade_skip(func, &plan);
        report.float_cyclic_loops_accelerated += 1;
    }
}

fn emit_cyclic_float_binade_skip(func: &mut IrFunction, plan: &AutonomousLoopPlan) {
    const MAX_CYCLE_POWER: i64 = 4096;
    const MAX_BINADE_ITERS: i64 = 4096;
    const TWO_52: i64 = 1_i64 << 52;
    const MAX_NORM: i64 = 0x7fef_ffff_ffff_ffff_u64 as i64;

    let acc_slot = plan.float_acc_slot.unwrap();
    let orig_body_blocks: Vec<IrBlock> = plan
        .body_indices
        .iter()
        .map(|&bi| func.blocks[bi].clone())
        .collect();
    let orig_vreg_types = func.vreg_types.clone();

    let mut next_bid = func.blocks.iter().map(|b| b.id.0).max().unwrap_or(0) + 1;
    let mut alloc_bb = || {
        let id = BlockId(next_bid);
        next_bid += 1;
        id
    };

    let brent_check_id = alloc_bb();
    let brent_power_id = alloc_bb();
    let brent_after_step_id = alloc_bb();
    let brent_adv_id = alloc_bb();
    let brent_reset_id = alloc_bb();
    let cycle_found_id = alloc_bb();
    let cycle_start_verify_id = alloc_bb();
    let cyc_header_id = alloc_bb();
    let cyc_after_body_id = alloc_bb();
    let cyc_signs_id = alloc_bb();
    let cyc_dispatch0_id = alloc_bb();
    let cyc_dispatch1_id = alloc_bb();
    let verify_done_id = alloc_bb();
    let verify_mono_id = alloc_bb();
    let binade_outer_id = alloc_bb();
    let binade_rem_id = alloc_bb();
    let binade_start_c1_id = alloc_bb();
    let after_c1_id = alloc_bb();
    let start_c2_id = alloc_bb();
    let after_c2_id = alloc_bb();
    let binade_jump_chk_id = alloc_bb();
    let binade_jump_id = alloc_bb();
    let skip_all_id = alloc_bb();
    let do_skip_all_id = alloc_bb();
    let tail_pre_id = alloc_bb();
    let (brent_body_entry_id, brent_body_blocks, _) = clone_body_region(
        func,
        &orig_body_blocks,
        plan.latch_id,
        brent_after_step_id,
        &mut alloc_bb,
        &orig_vreg_types,
        "fcyc_bb",
    );
    let (cyc_body_entry_id, cyc_body_blocks, cb_vmap) = clone_body_region(
        func,
        &orig_body_blocks,
        plan.latch_id,
        cyc_after_body_id,
        &mut alloc_bb,
        &orig_vreg_types,
        "fcyc_cb",
    );

    let power_slot = fresh_slot(func, "__fcyc_power".into(), IrType::Int);
    let lam_slot = fresh_slot(func, "__fcyc_lam".into(), IrType::Int);
    let anchor_s: Vec<SlotId> = plan
        .state_slots
        .iter()
        .enumerate()
        .map(|(k, s)| {
            let ty = func.slots[s.0 as usize].1;
            fresh_slot(func, format!("__fcyc_anc_s{k}"), ty)
        })
        .collect();
    let anchor_ai: Vec<SlotId> = plan
        .int_acc_slots
        .iter()
        .enumerate()
        .map(|(k, _)| fresh_slot(func, format!("__fcyc_anc_a{k}"), IrType::Int))
        .collect();
    let delta_ai: Vec<SlotId> = plan
        .int_acc_slots
        .iter()
        .enumerate()
        .map(|(k, _)| fresh_slot(func, format!("__fcyc_del_a{k}"), IrType::Int))
        .collect();
    let all_nonneg_slot = fresh_slot(func, "__fcyc_nonneg".into(), IrType::Int);
    let all_nonpos_slot = fresh_slot(func, "__fcyc_nonpos".into(), IrType::Int);
    let sign_mask_slot = fresh_slot(func, "__fcyc_smask".into(), IrType::Int);
    let binade_iters_slot = fresh_slot(func, "__fcyc_biters".into(), IrType::Int);
    let b0_slot = fresh_slot(func, "__fcyc_b0".into(), IrType::Int);
    let b1_slot = fresh_slot(func, "__fcyc_b1".into(), IrType::Int);
    let cyc_k_slot = fresh_slot(func, "__fcyc_k".into(), IrType::Int);
    let cyc_phase_slot = fresh_slot(func, "__fcyc_phase".into(), IrType::Int);

    // Preheader init.
    let mut pre_init = Vec::new();
    let c1 = fresh_vreg(func, IrType::Int);
    let c0 = fresh_vreg(func, IrType::Int);
    pre_init.push(IrInst::ConstInt { dst: c1, value: 1 });
    pre_init.push(IrInst::StoreSlot {
        slot: power_slot,
        val: c1,
    });
    pre_init.push(IrInst::ConstInt { dst: c0, value: 0 });
    pre_init.push(IrInst::StoreSlot {
        slot: lam_slot,
        val: c0,
    });
    for (&s, &a) in plan.state_slots.iter().zip(&anchor_s) {
        let ty = func.slots[s.0 as usize].1;
        let v = fresh_vreg(func, ty);
        pre_init.push(IrInst::LoadSlot { dst: v, slot: s });
        pre_init.push(IrInst::StoreSlot { slot: a, val: v });
    }
    for (&acc, &anc) in plan.int_acc_slots.iter().zip(&anchor_ai) {
        let v = fresh_vreg(func, IrType::Int);
        pre_init.push(IrInst::LoadSlot { dst: v, slot: acc });
        pre_init.push(IrInst::StoreSlot { slot: anc, val: v });
    }
    func.blocks[plan.preheader_idx].insts.extend(pre_init);
    func.blocks[plan.preheader_idx].term = IrTerminator::Jump(brent_check_id);

    // brent_check: i < limit
    let mut chk_insts = Vec::new();
    let cur_i = fresh_vreg(func, IrType::Int);
    chk_insts.push(IrInst::LoadSlot {
        dst: cur_i,
        slot: plan.counter_slot,
    });
    let lim = emit_limit_vreg(func, &mut chk_insts, plan.limit_vreg, plan.limit_const);
    let cond_lt = fresh_vreg(func, IrType::Bool);
    chk_insts.push(IrInst::BinOp {
        dst: cond_lt,
        op: IrBinOp::Lt,
        lhs: cur_i,
        rhs: lim,
    });

    // brent_power: power <= MAX_CYCLE_POWER
    let mut pow_insts = Vec::new();
    let cur_pow = fresh_vreg(func, IrType::Int);
    let max_pow = fresh_vreg(func, IrType::Int);
    let cond_pow = fresh_vreg(func, IrType::Bool);
    pow_insts.push(IrInst::LoadSlot {
        dst: cur_pow,
        slot: power_slot,
    });
    pow_insts.push(IrInst::ConstInt {
        dst: max_pow,
        value: MAX_CYCLE_POWER,
    });
    pow_insts.push(IrInst::BinOp {
        dst: cond_pow,
        op: IrBinOp::Lte,
        lhs: cur_pow,
        rhs: max_pow,
    });

    // brent_after_step
    let mut step_insts = Vec::new();
    let lam0 = fresh_vreg(func, IrType::Int);
    let one = fresh_vreg(func, IrType::Int);
    let lam1 = fresh_vreg(func, IrType::Int);
    step_insts.push(IrInst::LoadSlot {
        dst: lam0,
        slot: lam_slot,
    });
    step_insts.push(IrInst::ConstInt { dst: one, value: 1 });
    step_insts.push(IrInst::BinOp {
        dst: lam1,
        op: IrBinOp::Add,
        lhs: lam0,
        rhs: one,
    });
    step_insts.push(IrInst::StoreSlot {
        slot: lam_slot,
        val: lam1,
    });
    let matched = emit_state_match(func, &mut step_insts, &plan.state_slots, &anchor_s);

    // brent_adv
    let mut adv_insts = Vec::new();
    let cur_l = fresh_vreg(func, IrType::Int);
    let cur_p = fresh_vreg(func, IrType::Int);
    let eq_lp = fresh_vreg(func, IrType::Bool);
    adv_insts.push(IrInst::LoadSlot {
        dst: cur_l,
        slot: lam_slot,
    });
    adv_insts.push(IrInst::LoadSlot {
        dst: cur_p,
        slot: power_slot,
    });
    adv_insts.push(IrInst::BinOp {
        dst: eq_lp,
        op: IrBinOp::Eq,
        lhs: cur_l,
        rhs: cur_p,
    });

    // brent_reset
    let mut rst_insts = Vec::new();
    for (&s, &a) in plan.state_slots.iter().zip(&anchor_s) {
        let ty = func.slots[s.0 as usize].1;
        let v = fresh_vreg(func, ty);
        rst_insts.push(IrInst::LoadSlot { dst: v, slot: s });
        rst_insts.push(IrInst::StoreSlot { slot: a, val: v });
    }
    for (&acc, &anc) in plan.int_acc_slots.iter().zip(&anchor_ai) {
        let v = fresh_vreg(func, IrType::Int);
        rst_insts.push(IrInst::LoadSlot { dst: v, slot: acc });
        rst_insts.push(IrInst::StoreSlot { slot: anc, val: v });
    }
    let p_old = fresh_vreg(func, IrType::Int);
    let p_new = fresh_vreg(func, IrType::Int);
    let z0 = fresh_vreg(func, IrType::Int);
    rst_insts.push(IrInst::LoadSlot {
        dst: p_old,
        slot: power_slot,
    });
    rst_insts.push(IrInst::BinOp {
        dst: p_new,
        op: IrBinOp::Add,
        lhs: p_old,
        rhs: p_old,
    });
    rst_insts.push(IrInst::StoreSlot {
        slot: power_slot,
        val: p_new,
    });
    rst_insts.push(IrInst::ConstInt { dst: z0, value: 0 });
    rst_insts.push(IrInst::StoreSlot {
        slot: lam_slot,
        val: z0,
    });

    // cycle_found: compute delta_ai, verify i < limit && rem >= lam
    let mut cf_insts = Vec::new();
    for ((&acc, &anc), &del) in plan
        .int_acc_slots
        .iter()
        .zip(&anchor_ai)
        .zip(&delta_ai)
    {
        let ca = fresh_vreg(func, IrType::Int);
        let aa = fresh_vreg(func, IrType::Int);
        let dv = fresh_vreg(func, IrType::Int);
        cf_insts.push(IrInst::LoadSlot { dst: ca, slot: acc });
        cf_insts.push(IrInst::LoadSlot { dst: aa, slot: anc });
        cf_insts.push(IrInst::BinOp {
            dst: dv,
            op: IrBinOp::Sub,
            lhs: ca,
            rhs: aa,
        });
        cf_insts.push(IrInst::StoreSlot { slot: del, val: dv });
    }
    let cf_i = fresh_vreg(func, IrType::Int);
    cf_insts.push(IrInst::LoadSlot {
        dst: cf_i,
        slot: plan.counter_slot,
    });
    let cf_lim = emit_limit_vreg(func, &mut cf_insts, plan.limit_vreg, plan.limit_const);
    let cf_lt = fresh_vreg(func, IrType::Bool);
    cf_insts.push(IrInst::BinOp {
        dst: cf_lt,
        op: IrBinOp::Lt,
        lhs: cf_i,
        rhs: cf_lim,
    });
    let cf_rem = fresh_vreg(func, IrType::Int);
    cf_insts.push(IrInst::BinOp {
        dst: cf_rem,
        op: IrBinOp::Sub,
        lhs: cf_lim,
        rhs: cf_i,
    });
    let cf_lam = fresh_vreg(func, IrType::Int);
    cf_insts.push(IrInst::LoadSlot {
        dst: cf_lam,
        slot: lam_slot,
    });
    let cf_has_cycle = fresh_vreg(func, IrType::Bool);
    cf_insts.push(IrInst::BinOp {
        dst: cf_has_cycle,
        op: IrBinOp::Gte,
        lhs: cf_rem,
        rhs: cf_lam,
    });
    let cf_ok = fresh_vreg(func, IrType::Bool);
    cf_insts.push(IrInst::BinOp {
        dst: cf_ok,
        op: IrBinOp::And,
        lhs: cf_lt,
        rhs: cf_has_cycle,
    });

    // cycle_start_verify: save b0 = bits(acc), all_nonneg=1, all_nonpos=1, binade_iters=0, phase=0, k=0
    let mut csv_insts = Vec::new();
    let acc0 = fresh_vreg(func, IrType::Float);
    let acc0_b = fresh_vreg(func, IrType::Int);
    csv_insts.push(IrInst::LoadSlot {
        dst: acc0,
        slot: acc_slot,
    });
    csv_insts.push(IrInst::BitcastFloatToInt {
        dst: acc0_b,
        src: acc0,
    });
    csv_insts.push(IrInst::StoreSlot {
        slot: b0_slot,
        val: acc0_b,
    });
    let one_v = fresh_vreg(func, IrType::Int);
    let zero_v = fresh_vreg(func, IrType::Int);
    csv_insts.push(IrInst::ConstInt {
        dst: one_v,
        value: 1,
    });
    csv_insts.push(IrInst::ConstInt {
        dst: zero_v,
        value: 0,
    });
    csv_insts.push(IrInst::StoreSlot {
        slot: all_nonneg_slot,
        val: one_v,
    });
    csv_insts.push(IrInst::StoreSlot {
        slot: all_nonpos_slot,
        val: one_v,
    });
    csv_insts.push(IrInst::StoreSlot {
        slot: binade_iters_slot,
        val: zero_v,
    });
    csv_insts.push(IrInst::StoreSlot {
        slot: cyc_phase_slot,
        val: zero_v,
    });
    csv_insts.push(IrInst::StoreSlot {
        slot: cyc_k_slot,
        val: zero_v,
    });

    // cyc_header: if cyc_k < lam -> cyc_body else -> cyc_dispatch0
    let mut ch_insts = Vec::new();
    let ck = fresh_vreg(func, IrType::Int);
    let cl = fresh_vreg(func, IrType::Int);
    let ck_lt = fresh_vreg(func, IrType::Bool);
    ch_insts.push(IrInst::LoadSlot {
        dst: ck,
        slot: cyc_k_slot,
    });
    ch_insts.push(IrInst::LoadSlot {
        dst: cl,
        slot: lam_slot,
    });
    ch_insts.push(IrInst::BinOp {
        dst: ck_lt,
        op: IrBinOp::Lt,
        lhs: ck,
        rhs: cl,
    });

    // cyc_after_body: cyc_k += 1; if phase == 0 -> cyc_signs else -> cyc_header
    let mut cb_insts = Vec::new();
    let ck0 = fresh_vreg(func, IrType::Int);
    let c_one = fresh_vreg(func, IrType::Int);
    let ck1 = fresh_vreg(func, IrType::Int);
    cb_insts.push(IrInst::LoadSlot {
        dst: ck0,
        slot: cyc_k_slot,
    });
    cb_insts.push(IrInst::ConstInt {
        dst: c_one,
        value: 1,
    });
    cb_insts.push(IrInst::BinOp {
        dst: ck1,
        op: IrBinOp::Add,
        lhs: ck0,
        rhs: c_one,
    });
    cb_insts.push(IrInst::StoreSlot {
        slot: cyc_k_slot,
        val: ck1,
    });
    let ph_cur = fresh_vreg(func, IrType::Int);
    let ph_z = fresh_vreg(func, IrType::Int);
    let is_ph0 = fresh_vreg(func, IrType::Bool);
    cb_insts.push(IrInst::LoadSlot {
        dst: ph_cur,
        slot: cyc_phase_slot,
    });
    cb_insts.push(IrInst::ConstInt {
        dst: ph_z,
        value: 0,
    });
    cb_insts.push(IrInst::BinOp {
        dst: is_ph0,
        op: IrBinOp::Eq,
        lhs: ph_cur,
        rhs: ph_z,
    });

    // cyc_signs: update all_nonneg_slot and all_nonpos_slot for every float term added in body.
    let mut cs_insts = Vec::new();
    let c_zero = fresh_vreg(func, IrType::Int);
    let c_min = fresh_vreg(func, IrType::Int);
    let c_max_norm = fresh_vreg(func, IrType::Int);
    cs_insts.push(IrInst::ConstInt {
        dst: c_zero,
        value: 0,
    });
    cs_insts.push(IrInst::ConstInt {
        dst: c_min,
        value: i64::MIN,
    });
    cs_insts.push(IrInst::ConstInt {
        dst: c_max_norm,
        value: MAX_NORM,
    });
    for &(orig_term, is_sub) in &plan.float_terms {
        let tv = cb_vmap.get(&orig_term).copied().unwrap_or(orig_term);
        let raw = fresh_vreg(func, IrType::Int);
        cs_insts.push(IrInst::BitcastFloatToInt { dst: raw, src: tv });
        let eff = if is_sub {
            let flipped = fresh_vreg(func, IrType::Int);
            cs_insts.push(IrInst::BinOp {
                dst: flipped,
                op: IrBinOp::Add,
                lhs: raw,
                rhs: c_min,
            });
            flipped
        } else {
            raw
        };
        let ge0 = fresh_vreg(func, IrType::Bool);
        let le_max = fresh_vreg(func, IrType::Bool);
        let pos_fin = fresh_vreg(func, IrType::Bool);
        let is_nz = fresh_vreg(func, IrType::Bool);
        let ok_nn = fresh_vreg(func, IrType::Bool);
        cs_insts.push(IrInst::BinOp {
            dst: ge0,
            op: IrBinOp::Gte,
            lhs: eff,
            rhs: c_zero,
        });
        cs_insts.push(IrInst::BinOp {
            dst: le_max,
            op: IrBinOp::Lte,
            lhs: eff,
            rhs: c_max_norm,
        });
        cs_insts.push(IrInst::BinOp {
            dst: pos_fin,
            op: IrBinOp::And,
            lhs: ge0,
            rhs: le_max,
        });
        cs_insts.push(IrInst::BinOp {
            dst: is_nz,
            op: IrBinOp::Eq,
            lhs: eff,
            rhs: c_min,
        });
        cs_insts.push(IrInst::BinOp {
            dst: ok_nn,
            op: IrBinOp::Or,
            lhs: pos_fin,
            rhs: is_nz,
        });
        let cur_nn = fresh_vreg(func, IrType::Int);
        let next_nn = fresh_vreg(func, IrType::Int);
        cs_insts.push(IrInst::LoadSlot {
            dst: cur_nn,
            slot: all_nonneg_slot,
        });
        cs_insts.push(IrInst::Select {
            dst: next_nn,
            cond: ok_nn,
            then_val: cur_nn,
            else_val: c_zero,
        });
        cs_insts.push(IrInst::StoreSlot {
            slot: all_nonneg_slot,
            val: next_nn,
        });

        let flip = fresh_vreg(func, IrType::Int);
        let f_ge0 = fresh_vreg(func, IrType::Bool);
        let f_le_max = fresh_vreg(func, IrType::Bool);
        let neg_fin = fresh_vreg(func, IrType::Bool);
        let is_pz = fresh_vreg(func, IrType::Bool);
        let ok_np = fresh_vreg(func, IrType::Bool);
        cs_insts.push(IrInst::BinOp {
            dst: flip,
            op: IrBinOp::Add,
            lhs: eff,
            rhs: c_min,
        });
        cs_insts.push(IrInst::BinOp {
            dst: f_ge0,
            op: IrBinOp::Gte,
            lhs: flip,
            rhs: c_zero,
        });
        cs_insts.push(IrInst::BinOp {
            dst: f_le_max,
            op: IrBinOp::Lte,
            lhs: flip,
            rhs: c_max_norm,
        });
        cs_insts.push(IrInst::BinOp {
            dst: neg_fin,
            op: IrBinOp::And,
            lhs: f_ge0,
            rhs: f_le_max,
        });
        cs_insts.push(IrInst::BinOp {
            dst: is_pz,
            op: IrBinOp::Eq,
            lhs: eff,
            rhs: c_zero,
        });
        cs_insts.push(IrInst::BinOp {
            dst: ok_np,
            op: IrBinOp::Or,
            lhs: neg_fin,
            rhs: is_pz,
        });
        let cur_np = fresh_vreg(func, IrType::Int);
        let next_np = fresh_vreg(func, IrType::Int);
        cs_insts.push(IrInst::LoadSlot {
            dst: cur_np,
            slot: all_nonpos_slot,
        });
        cs_insts.push(IrInst::Select {
            dst: next_np,
            cond: ok_np,
            then_val: cur_np,
            else_val: c_zero,
        });
        cs_insts.push(IrInst::StoreSlot {
            slot: all_nonpos_slot,
            val: next_np,
        });
    }

    // cyc_dispatch0: phase == 0 -> verify_done else -> cyc_dispatch1
    let mut cd0_insts = Vec::new();
    let d_ph0 = fresh_vreg(func, IrType::Int);
    let d_z0 = fresh_vreg(func, IrType::Int);
    let d_eq0 = fresh_vreg(func, IrType::Bool);
    cd0_insts.push(IrInst::LoadSlot {
        dst: d_ph0,
        slot: cyc_phase_slot,
    });
    cd0_insts.push(IrInst::ConstInt {
        dst: d_z0,
        value: 0,
    });
    cd0_insts.push(IrInst::BinOp {
        dst: d_eq0,
        op: IrBinOp::Eq,
        lhs: d_ph0,
        rhs: d_z0,
    });

    // cyc_dispatch1: phase == 1 -> after_c1 else -> after_c2
    let mut cd1_insts = Vec::new();
    let d_ph1 = fresh_vreg(func, IrType::Int);
    let d_o1 = fresh_vreg(func, IrType::Int);
    let d_eq1 = fresh_vreg(func, IrType::Bool);
    cd1_insts.push(IrInst::LoadSlot {
        dst: d_ph1,
        slot: cyc_phase_slot,
    });
    cd1_insts.push(IrInst::ConstInt {
        dst: d_o1,
        value: 1,
    });
    cd1_insts.push(IrInst::BinOp {
        dst: d_eq1,
        op: IrBinOp::Eq,
        lhs: d_ph1,
        rhs: d_o1,
    });

    // verify_done: if bits(acc) == b0 -> skip_all else -> verify_mono
    let mut vd_insts = Vec::new();
    let v_acc = fresh_vreg(func, IrType::Float);
    let v_b1 = fresh_vreg(func, IrType::Int);
    let v_b0 = fresh_vreg(func, IrType::Int);
    let v_stag = fresh_vreg(func, IrType::Bool);
    vd_insts.push(IrInst::LoadSlot {
        dst: v_acc,
        slot: acc_slot,
    });
    vd_insts.push(IrInst::BitcastFloatToInt {
        dst: v_b1,
        src: v_acc,
    });
    vd_insts.push(IrInst::LoadSlot {
        dst: v_b0,
        slot: b0_slot,
    });
    vd_insts.push(IrInst::BinOp {
        dst: v_stag,
        op: IrBinOp::Eq,
        lhs: v_b1,
        rhs: v_b0,
    });

    // verify_mono: check all_nonneg != 0 || all_nonpos != 0; store sign_mask_slot
    let mut vm_insts = Vec::new();
    let v_nn = fresh_vreg(func, IrType::Int);
    let v_np = fresh_vreg(func, IrType::Int);
    let v_z = fresh_vreg(func, IrType::Int);
    let v_min = fresh_vreg(func, IrType::Int);
    let v_nn_ok = fresh_vreg(func, IrType::Bool);
    let v_np_ok = fresh_vreg(func, IrType::Bool);
    let v_mono = fresh_vreg(func, IrType::Bool);
    let v_mask = fresh_vreg(func, IrType::Int);
    vm_insts.push(IrInst::LoadSlot {
        dst: v_nn,
        slot: all_nonneg_slot,
    });
    vm_insts.push(IrInst::LoadSlot {
        dst: v_np,
        slot: all_nonpos_slot,
    });
    vm_insts.push(IrInst::ConstInt { dst: v_z, value: 0 });
    vm_insts.push(IrInst::ConstInt {
        dst: v_min,
        value: i64::MIN,
    });
    vm_insts.push(IrInst::BinOp {
        dst: v_nn_ok,
        op: IrBinOp::Neq,
        lhs: v_nn,
        rhs: v_z,
    });
    vm_insts.push(IrInst::BinOp {
        dst: v_np_ok,
        op: IrBinOp::Neq,
        lhs: v_np,
        rhs: v_z,
    });
    vm_insts.push(IrInst::BinOp {
        dst: v_mono,
        op: IrBinOp::Or,
        lhs: v_nn_ok,
        rhs: v_np_ok,
    });
    vm_insts.push(IrInst::Select {
        dst: v_mask,
        cond: v_nn_ok,
        then_val: v_z,
        else_val: v_min,
    });
    vm_insts.push(IrInst::StoreSlot {
        slot: sign_mask_slot,
        val: v_mask,
    });

    // binade_outer: binade_iters += 1; check binade_iters <= MAX && i < limit
    let mut bo_insts = Vec::new();
    let bi0 = fresh_vreg(func, IrType::Int);
    let bi_one = fresh_vreg(func, IrType::Int);
    let bi1 = fresh_vreg(func, IrType::Int);
    let bi_max = fresh_vreg(func, IrType::Int);
    let bi_ok = fresh_vreg(func, IrType::Bool);
    bo_insts.push(IrInst::LoadSlot {
        dst: bi0,
        slot: binade_iters_slot,
    });
    bo_insts.push(IrInst::ConstInt {
        dst: bi_one,
        value: 1,
    });
    bo_insts.push(IrInst::BinOp {
        dst: bi1,
        op: IrBinOp::Add,
        lhs: bi0,
        rhs: bi_one,
    });
    bo_insts.push(IrInst::StoreSlot {
        slot: binade_iters_slot,
        val: bi1,
    });
    bo_insts.push(IrInst::ConstInt {
        dst: bi_max,
        value: MAX_BINADE_ITERS,
    });
    bo_insts.push(IrInst::BinOp {
        dst: bi_ok,
        op: IrBinOp::Lte,
        lhs: bi1,
        rhs: bi_max,
    });
    let bo_i = fresh_vreg(func, IrType::Int);
    bo_insts.push(IrInst::LoadSlot {
        dst: bo_i,
        slot: plan.counter_slot,
    });
    let bo_lim = emit_limit_vreg(func, &mut bo_insts, plan.limit_vreg, plan.limit_const);
    let bo_lt = fresh_vreg(func, IrType::Bool);
    bo_insts.push(IrInst::BinOp {
        dst: bo_lt,
        op: IrBinOp::Lt,
        lhs: bo_i,
        rhs: bo_lim,
    });
    let bo_cont = fresh_vreg(func, IrType::Bool);
    bo_insts.push(IrInst::BinOp {
        dst: bo_cont,
        op: IrBinOp::And,
        lhs: bi_ok,
        rhs: bo_lt,
    });

    // binade_rem: check rem > 0 && rem / lam >= 2
    let mut br_insts = Vec::new();
    let br_rem = fresh_vreg(func, IrType::Int);
    let br_z = fresh_vreg(func, IrType::Int);
    let br_pos = fresh_vreg(func, IrType::Bool);
    let br_lam = fresh_vreg(func, IrType::Int);
    let br_two = fresh_vreg(func, IrType::Int);
    let br_cyc = fresh_vreg(func, IrType::Int);
    let br_ge2 = fresh_vreg(func, IrType::Bool);
    let br_ok = fresh_vreg(func, IrType::Bool);
    br_insts.push(IrInst::BinOp {
        dst: br_rem,
        op: IrBinOp::Sub,
        lhs: bo_lim,
        rhs: bo_i,
    });
    br_insts.push(IrInst::ConstInt {
        dst: br_z,
        value: 0,
    });
    br_insts.push(IrInst::BinOp {
        dst: br_pos,
        op: IrBinOp::Gt,
        lhs: br_rem,
        rhs: br_z,
    });
    br_insts.push(IrInst::LoadSlot {
        dst: br_lam,
        slot: lam_slot,
    });
    br_insts.push(IrInst::BinOp {
        dst: br_cyc,
        op: IrBinOp::Div,
        lhs: br_rem,
        rhs: br_lam,
    });
    br_insts.push(IrInst::ConstInt {
        dst: br_two,
        value: 2,
    });
    br_insts.push(IrInst::BinOp {
        dst: br_ge2,
        op: IrBinOp::Gte,
        lhs: br_cyc,
        rhs: br_two,
    });
    br_insts.push(IrInst::BinOp {
        dst: br_ok,
        op: IrBinOp::And,
        lhs: br_pos,
        rhs: br_ge2,
    });

    // binade_start_c1: b0 = bits(acc), phase = 1, k = 0 -> cyc_header
    let mut sc1_insts = Vec::new();
    let sc1_acc = fresh_vreg(func, IrType::Float);
    let sc1_b0 = fresh_vreg(func, IrType::Int);
    let sc1_p1 = fresh_vreg(func, IrType::Int);
    let sc1_z = fresh_vreg(func, IrType::Int);
    sc1_insts.push(IrInst::LoadSlot {
        dst: sc1_acc,
        slot: acc_slot,
    });
    sc1_insts.push(IrInst::BitcastFloatToInt {
        dst: sc1_b0,
        src: sc1_acc,
    });
    sc1_insts.push(IrInst::StoreSlot {
        slot: b0_slot,
        val: sc1_b0,
    });
    sc1_insts.push(IrInst::ConstInt {
        dst: sc1_p1,
        value: 1,
    });
    sc1_insts.push(IrInst::StoreSlot {
        slot: cyc_phase_slot,
        val: sc1_p1,
    });
    sc1_insts.push(IrInst::ConstInt {
        dst: sc1_z,
        value: 0,
    });
    sc1_insts.push(IrInst::StoreSlot {
        slot: cyc_k_slot,
        val: sc1_z,
    });

    // after_c1: b1 = bits(acc); if b1 == b0 -> skip_all else -> start_c2
    let mut ac1_insts = Vec::new();
    let ac1_acc = fresh_vreg(func, IrType::Float);
    let ac1_b1 = fresh_vreg(func, IrType::Int);
    let ac1_b0 = fresh_vreg(func, IrType::Int);
    let ac1_stag = fresh_vreg(func, IrType::Bool);
    ac1_insts.push(IrInst::LoadSlot {
        dst: ac1_acc,
        slot: acc_slot,
    });
    ac1_insts.push(IrInst::BitcastFloatToInt {
        dst: ac1_b1,
        src: ac1_acc,
    });
    ac1_insts.push(IrInst::StoreSlot {
        slot: b1_slot,
        val: ac1_b1,
    });
    ac1_insts.push(IrInst::LoadSlot {
        dst: ac1_b0,
        slot: b0_slot,
    });
    ac1_insts.push(IrInst::BinOp {
        dst: ac1_stag,
        op: IrBinOp::Eq,
        lhs: ac1_b1,
        rhs: ac1_b0,
    });

    // start_c2: phase = 2, k = 0 -> cyc_header
    let mut sc2_insts = Vec::new();
    let sc2_p2 = fresh_vreg(func, IrType::Int);
    let sc2_z = fresh_vreg(func, IrType::Int);
    sc2_insts.push(IrInst::ConstInt {
        dst: sc2_p2,
        value: 2,
    });
    sc2_insts.push(IrInst::StoreSlot {
        slot: cyc_phase_slot,
        val: sc2_p2,
    });
    sc2_insts.push(IrInst::ConstInt {
        dst: sc2_z,
        value: 0,
    });
    sc2_insts.push(IrInst::StoreSlot {
        slot: cyc_k_slot,
        val: sc2_z,
    });

    // after_c2: b2 = bits(acc); if b2 == b1 -> skip_all else -> binade_jump_chk
    let mut ac2_insts = Vec::new();
    let ac2_acc = fresh_vreg(func, IrType::Float);
    let ac2_b2 = fresh_vreg(func, IrType::Int);
    let ac2_b1 = fresh_vreg(func, IrType::Int);
    let ac2_stag = fresh_vreg(func, IrType::Bool);
    ac2_insts.push(IrInst::LoadSlot {
        dst: ac2_acc,
        slot: acc_slot,
    });
    ac2_insts.push(IrInst::BitcastFloatToInt {
        dst: ac2_b2,
        src: ac2_acc,
    });
    ac2_insts.push(IrInst::LoadSlot {
        dst: ac2_b1,
        slot: b1_slot,
    });
    ac2_insts.push(IrInst::BinOp {
        dst: ac2_stag,
        op: IrBinOp::Eq,
        lhs: ac2_b2,
        rhs: ac2_b1,
    });

    // binade_jump_chk: verify u0, u1, u2 all normal in same binade and d2 = u2 - u1 > 0
    let mut bjc_insts = Vec::new();
    let bj_mask = fresh_vreg(func, IrType::Int);
    let bj_b0 = fresh_vreg(func, IrType::Int);
    let bj_u0 = fresh_vreg(func, IrType::Int);
    let bj_u1 = fresh_vreg(func, IrType::Int);
    let bj_u2 = fresh_vreg(func, IrType::Int);
    let bj_two52 = fresh_vreg(func, IrType::Int);
    let bj_max_n = fresh_vreg(func, IrType::Int);
    let bj_zero = fresh_vreg(func, IrType::Int);
    bjc_insts.push(IrInst::LoadSlot {
        dst: bj_mask,
        slot: sign_mask_slot,
    });
    bjc_insts.push(IrInst::LoadSlot {
        dst: bj_b0,
        slot: b0_slot,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: bj_u0,
        op: IrBinOp::Add,
        lhs: bj_b0,
        rhs: bj_mask,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: bj_u1,
        op: IrBinOp::Add,
        lhs: ac2_b1,
        rhs: bj_mask,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: bj_u2,
        op: IrBinOp::Add,
        lhs: ac2_b2,
        rhs: bj_mask,
    });
    bjc_insts.push(IrInst::ConstInt {
        dst: bj_two52,
        value: TWO_52,
    });
    bjc_insts.push(IrInst::ConstInt {
        dst: bj_max_n,
        value: MAX_NORM,
    });
    bjc_insts.push(IrInst::ConstInt {
        dst: bj_zero,
        value: 0,
    });
    let mut all_ok: Option<VReg> = None;
    let mut and_cond = |func: &mut IrFunction, out: &mut Vec<IrInst>, c: VReg| {
        all_ok = Some(if let Some(prev) = all_ok {
            let next = fresh_vreg(func, IrType::Bool);
            out.push(IrInst::BinOp {
                dst: next,
                op: IrBinOp::And,
                lhs: prev,
                rhs: c,
            });
            next
        } else {
            c
        });
    };
    for u in [bj_u0, bj_u1, bj_u2] {
        let ge = fresh_vreg(func, IrType::Bool);
        let le = fresh_vreg(func, IrType::Bool);
        bjc_insts.push(IrInst::BinOp {
            dst: ge,
            op: IrBinOp::Gte,
            lhs: u,
            rhs: bj_two52,
        });
        bjc_insts.push(IrInst::BinOp {
            dst: le,
            op: IrBinOp::Lte,
            lhs: u,
            rhs: bj_max_n,
        });
        and_cond(func, &mut bjc_insts, ge);
        and_cond(func, &mut bjc_insts, le);
    }
    let e0 = fresh_vreg(func, IrType::Int);
    let e1 = fresh_vreg(func, IrType::Int);
    let e2 = fresh_vreg(func, IrType::Int);
    let eq01 = fresh_vreg(func, IrType::Bool);
    let eq12 = fresh_vreg(func, IrType::Bool);
    bjc_insts.push(IrInst::BinOp {
        dst: e0,
        op: IrBinOp::Div,
        lhs: bj_u0,
        rhs: bj_two52,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: e1,
        op: IrBinOp::Div,
        lhs: bj_u1,
        rhs: bj_two52,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: e2,
        op: IrBinOp::Div,
        lhs: bj_u2,
        rhs: bj_two52,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: eq01,
        op: IrBinOp::Eq,
        lhs: e0,
        rhs: e1,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: eq12,
        op: IrBinOp::Eq,
        lhs: e1,
        rhs: e2,
    });
    and_cond(func, &mut bjc_insts, eq01);
    and_cond(func, &mut bjc_insts, eq12);

    let d2 = fresh_vreg(func, IrType::Int);
    let d2_pos = fresh_vreg(func, IrType::Bool);
    bjc_insts.push(IrInst::BinOp {
        dst: d2,
        op: IrBinOp::Sub,
        lhs: bj_u2,
        rhs: bj_u1,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: d2_pos,
        op: IrBinOp::Gt,
        lhs: d2,
        rhs: bj_zero,
    });
    and_cond(func, &mut bjc_insts, d2_pos);

    let j_i = fresh_vreg(func, IrType::Int);
    bjc_insts.push(IrInst::LoadSlot {
        dst: j_i,
        slot: plan.counter_slot,
    });
    let j_lim = emit_limit_vreg(func, &mut bjc_insts, plan.limit_vreg, plan.limit_const);
    let j_lt = fresh_vreg(func, IrType::Bool);
    let j_rem = fresh_vreg(func, IrType::Int);
    let j_rem_pos = fresh_vreg(func, IrType::Bool);
    bjc_insts.push(IrInst::BinOp {
        dst: j_lt,
        op: IrBinOp::Lt,
        lhs: j_i,
        rhs: j_lim,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: j_rem,
        op: IrBinOp::Sub,
        lhs: j_lim,
        rhs: j_i,
    });
    bjc_insts.push(IrInst::BinOp {
        dst: j_rem_pos,
        op: IrBinOp::Gt,
        lhs: j_rem,
        rhs: bj_zero,
    });
    and_cond(func, &mut bjc_insts, j_lt);
    and_cond(func, &mut bjc_insts, j_rem_pos);
    let can_binade_jump = all_ok.unwrap();

    // binade_jump:
    //   binade_hi = (e2 + 1) * TWO_52 - 1
    //   room = binade_hi - u2
    //   take = min(j_rem / lam, room / d2)
    //   acc = BitcastIntToFloat((u2 + take * d2) + mask)
    //   i += take * lam; A_int += take * delta_ai
    let mut bj_insts = Vec::new();
    let j_one = fresh_vreg(func, IrType::Int);
    let e2_p1 = fresh_vreg(func, IrType::Int);
    let next_bin = fresh_vreg(func, IrType::Int);
    let bin_hi = fresh_vreg(func, IrType::Int);
    let room = fresh_vreg(func, IrType::Int);
    let j_lam = fresh_vreg(func, IrType::Int);
    let rem_cyc = fresh_vreg(func, IrType::Int);
    let max_bin = fresh_vreg(func, IrType::Int);
    let take_lt = fresh_vreg(func, IrType::Bool);
    let take = fresh_vreg(func, IrType::Int);
    let u_delta = fresh_vreg(func, IrType::Int);
    let u_new = fresh_vreg(func, IrType::Int);
    let b_new = fresh_vreg(func, IrType::Int);
    let acc_new = fresh_vreg(func, IrType::Float);
    let step_skip = fresh_vreg(func, IrType::Int);
    let i_new = fresh_vreg(func, IrType::Int);

    bj_insts.push(IrInst::ConstInt {
        dst: j_one,
        value: 1,
    });
    bj_insts.push(IrInst::BinOp {
        dst: e2_p1,
        op: IrBinOp::Add,
        lhs: e2,
        rhs: j_one,
    });
    bj_insts.push(IrInst::BinOp {
        dst: next_bin,
        op: IrBinOp::Mul,
        lhs: e2_p1,
        rhs: bj_two52,
    });
    bj_insts.push(IrInst::BinOp {
        dst: bin_hi,
        op: IrBinOp::Sub,
        lhs: next_bin,
        rhs: j_one,
    });
    bj_insts.push(IrInst::BinOp {
        dst: room,
        op: IrBinOp::Sub,
        lhs: bin_hi,
        rhs: bj_u2,
    });
    bj_insts.push(IrInst::LoadSlot {
        dst: j_lam,
        slot: lam_slot,
    });
    bj_insts.push(IrInst::BinOp {
        dst: rem_cyc,
        op: IrBinOp::Div,
        lhs: j_rem,
        rhs: j_lam,
    });
    bj_insts.push(IrInst::BinOp {
        dst: max_bin,
        op: IrBinOp::Div,
        lhs: room,
        rhs: d2,
    });
    bj_insts.push(IrInst::BinOp {
        dst: take_lt,
        op: IrBinOp::Lt,
        lhs: rem_cyc,
        rhs: max_bin,
    });
    bj_insts.push(IrInst::Select {
        dst: take,
        cond: take_lt,
        then_val: rem_cyc,
        else_val: max_bin,
    });
    bj_insts.push(IrInst::BinOp {
        dst: u_delta,
        op: IrBinOp::Mul,
        lhs: take,
        rhs: d2,
    });
    bj_insts.push(IrInst::BinOp {
        dst: u_new,
        op: IrBinOp::Add,
        lhs: bj_u2,
        rhs: u_delta,
    });
    bj_insts.push(IrInst::BinOp {
        dst: b_new,
        op: IrBinOp::Add,
        lhs: u_new,
        rhs: bj_mask,
    });
    bj_insts.push(IrInst::BitcastIntToFloat {
        dst: acc_new,
        src: b_new,
    });
    bj_insts.push(IrInst::StoreSlot {
        slot: acc_slot,
        val: acc_new,
    });
    bj_insts.push(IrInst::BinOp {
        dst: step_skip,
        op: IrBinOp::Mul,
        lhs: take,
        rhs: j_lam,
    });
    bj_insts.push(IrInst::BinOp {
        dst: i_new,
        op: IrBinOp::Add,
        lhs: j_i,
        rhs: step_skip,
    });
    bj_insts.push(IrInst::StoreSlot {
        slot: plan.counter_slot,
        val: i_new,
    });
    for (&acc, &del) in plan.int_acc_slots.iter().zip(&delta_ai) {
        let ca = fresh_vreg(func, IrType::Int);
        let dv = fresh_vreg(func, IrType::Int);
        let prod = fresh_vreg(func, IrType::Int);
        let na = fresh_vreg(func, IrType::Int);
        bj_insts.push(IrInst::LoadSlot { dst: ca, slot: acc });
        bj_insts.push(IrInst::LoadSlot { dst: dv, slot: del });
        bj_insts.push(IrInst::BinOp {
            dst: prod,
            op: IrBinOp::Mul,
            lhs: take,
            rhs: dv,
        });
        bj_insts.push(IrInst::BinOp {
            dst: na,
            op: IrBinOp::Add,
            lhs: ca,
            rhs: prod,
        });
        bj_insts.push(IrInst::StoreSlot { slot: acc, val: na });
    }

    // skip_all: when acc bits are a fixed point of the cycle, skip all remaining full cycles.
    let mut sa_insts = Vec::new();
    let sa_i = fresh_vreg(func, IrType::Int);
    sa_insts.push(IrInst::LoadSlot {
        dst: sa_i,
        slot: plan.counter_slot,
    });
    let sa_lim = emit_limit_vreg(func, &mut sa_insts, plan.limit_vreg, plan.limit_const);
    let sa_lt = fresh_vreg(func, IrType::Bool);
    let sa_rem = fresh_vreg(func, IrType::Int);
    let sa_z = fresh_vreg(func, IrType::Int);
    let sa_pos = fresh_vreg(func, IrType::Bool);
    let sa_ok = fresh_vreg(func, IrType::Bool);
    sa_insts.push(IrInst::BinOp {
        dst: sa_lt,
        op: IrBinOp::Lt,
        lhs: sa_i,
        rhs: sa_lim,
    });
    sa_insts.push(IrInst::BinOp {
        dst: sa_rem,
        op: IrBinOp::Sub,
        lhs: sa_lim,
        rhs: sa_i,
    });
    sa_insts.push(IrInst::ConstInt {
        dst: sa_z,
        value: 0,
    });
    sa_insts.push(IrInst::BinOp {
        dst: sa_pos,
        op: IrBinOp::Gt,
        lhs: sa_rem,
        rhs: sa_z,
    });
    sa_insts.push(IrInst::BinOp {
        dst: sa_ok,
        op: IrBinOp::And,
        lhs: sa_lt,
        rhs: sa_pos,
    });

    // do_skip_all
    let mut dsa_insts = Vec::new();
    let dsa_lam = fresh_vreg(func, IrType::Int);
    let dsa_q = fresh_vreg(func, IrType::Int);
    let dsa_skip = fresh_vreg(func, IrType::Int);
    let dsa_inew = fresh_vreg(func, IrType::Int);
    dsa_insts.push(IrInst::LoadSlot {
        dst: dsa_lam,
        slot: lam_slot,
    });
    dsa_insts.push(IrInst::BinOp {
        dst: dsa_q,
        op: IrBinOp::Div,
        lhs: sa_rem,
        rhs: dsa_lam,
    });
    dsa_insts.push(IrInst::BinOp {
        dst: dsa_skip,
        op: IrBinOp::Mul,
        lhs: dsa_q,
        rhs: dsa_lam,
    });
    dsa_insts.push(IrInst::BinOp {
        dst: dsa_inew,
        op: IrBinOp::Add,
        lhs: sa_i,
        rhs: dsa_skip,
    });
    dsa_insts.push(IrInst::StoreSlot {
        slot: plan.counter_slot,
        val: dsa_inew,
    });
    for (&acc, &del) in plan.int_acc_slots.iter().zip(&delta_ai) {
        let ca = fresh_vreg(func, IrType::Int);
        let dv = fresh_vreg(func, IrType::Int);
        let prod = fresh_vreg(func, IrType::Int);
        let na = fresh_vreg(func, IrType::Int);
        dsa_insts.push(IrInst::LoadSlot { dst: ca, slot: acc });
        dsa_insts.push(IrInst::LoadSlot { dst: dv, slot: del });
        dsa_insts.push(IrInst::BinOp {
            dst: prod,
            op: IrBinOp::Mul,
            lhs: dsa_q,
            rhs: dv,
        });
        dsa_insts.push(IrInst::BinOp {
            dst: na,
            op: IrBinOp::Add,
            lhs: ca,
            rhs: prod,
        });
        dsa_insts.push(IrInst::StoreSlot { slot: acc, val: na });
    }

    let mut new_blocks = vec![
        IrBlock {
            id: brent_check_id,
            label: format!("fcyc_check_{}", brent_check_id.0),
            insts: chk_insts,
            term: IrTerminator::Branch {
                cond: cond_lt,
                then_bb: brent_power_id,
                else_bb: plan.exit_bb,
            },
        },
        IrBlock {
            id: brent_power_id,
            label: format!("fcyc_pow_{}", brent_power_id.0),
            insts: pow_insts,
            term: IrTerminator::Branch {
                cond: cond_pow,
                then_bb: brent_body_entry_id,
                else_bb: tail_pre_id,
            },
        },
    ];
    new_blocks.extend(brent_body_blocks);
    new_blocks.extend([
        IrBlock {
            id: brent_after_step_id,
            label: format!("fcyc_step_{}", brent_after_step_id.0),
            insts: step_insts,
            term: IrTerminator::Branch {
                cond: matched,
                then_bb: cycle_found_id,
                else_bb: brent_adv_id,
            },
        },
        IrBlock {
            id: brent_adv_id,
            label: format!("fcyc_adv_{}", brent_adv_id.0),
            insts: adv_insts,
            term: IrTerminator::Branch {
                cond: eq_lp,
                then_bb: brent_reset_id,
                else_bb: brent_check_id,
            },
        },
        IrBlock {
            id: brent_reset_id,
            label: format!("fcyc_rst_{}", brent_reset_id.0),
            insts: rst_insts,
            term: IrTerminator::Jump(brent_check_id),
        },
        IrBlock {
            id: cycle_found_id,
            label: format!("fcyc_found_{}", cycle_found_id.0),
            insts: cf_insts,
            term: IrTerminator::Branch {
                cond: cf_ok,
                then_bb: cycle_start_verify_id,
                else_bb: tail_pre_id,
            },
        },
        IrBlock {
            id: cycle_start_verify_id,
            label: format!("fcyc_sv_{}", cycle_start_verify_id.0),
            insts: csv_insts,
            term: IrTerminator::Jump(cyc_header_id),
        },
        IrBlock {
            id: cyc_header_id,
            label: format!("fcyc_ch_{}", cyc_header_id.0),
            insts: ch_insts,
            term: IrTerminator::Branch {
                cond: ck_lt,
                then_bb: cyc_body_entry_id,
                else_bb: cyc_dispatch0_id,
            },
        },
    ]);
    new_blocks.extend(cyc_body_blocks);
    new_blocks.extend([
        IrBlock {
            id: cyc_after_body_id,
            label: format!("fcyc_ca_{}", cyc_after_body_id.0),
            insts: cb_insts,
            term: IrTerminator::Branch {
                cond: is_ph0,
                then_bb: cyc_signs_id,
                else_bb: cyc_header_id,
            },
        },
        IrBlock {
            id: cyc_signs_id,
            label: format!("fcyc_cs_{}", cyc_signs_id.0),
            insts: cs_insts,
            term: IrTerminator::Jump(cyc_header_id),
        },
        IrBlock {
            id: cyc_dispatch0_id,
            label: format!("fcyc_cd0_{}", cyc_dispatch0_id.0),
            insts: cd0_insts,
            term: IrTerminator::Branch {
                cond: d_eq0,
                then_bb: verify_done_id,
                else_bb: cyc_dispatch1_id,
            },
        },
        IrBlock {
            id: cyc_dispatch1_id,
            label: format!("fcyc_cd1_{}", cyc_dispatch1_id.0),
            insts: cd1_insts,
            term: IrTerminator::Branch {
                cond: d_eq1,
                then_bb: after_c1_id,
                else_bb: after_c2_id,
            },
        },
        IrBlock {
            id: verify_done_id,
            label: format!("fcyc_vd_{}", verify_done_id.0),
            insts: vd_insts,
            term: IrTerminator::Branch {
                cond: v_stag,
                then_bb: skip_all_id,
                else_bb: verify_mono_id,
            },
        },
        IrBlock {
            id: verify_mono_id,
            label: format!("fcyc_vm_{}", verify_mono_id.0),
            insts: vm_insts,
            term: IrTerminator::Branch {
                cond: v_mono,
                then_bb: binade_outer_id,
                else_bb: tail_pre_id,
            },
        },
        IrBlock {
            id: binade_outer_id,
            label: format!("fcyc_bo_{}", binade_outer_id.0),
            insts: bo_insts,
            term: IrTerminator::Branch {
                cond: bo_cont,
                then_bb: binade_rem_id,
                else_bb: tail_pre_id,
            },
        },
        IrBlock {
            id: binade_rem_id,
            label: format!("fcyc_br_{}", binade_rem_id.0),
            insts: br_insts,
            term: IrTerminator::Branch {
                cond: br_ok,
                then_bb: binade_start_c1_id,
                else_bb: tail_pre_id,
            },
        },
        IrBlock {
            id: binade_start_c1_id,
            label: format!("fcyc_sc1_{}", binade_start_c1_id.0),
            insts: sc1_insts,
            term: IrTerminator::Jump(cyc_header_id),
        },
        IrBlock {
            id: after_c1_id,
            label: format!("fcyc_ac1_{}", after_c1_id.0),
            insts: ac1_insts,
            term: IrTerminator::Branch {
                cond: ac1_stag,
                then_bb: skip_all_id,
                else_bb: start_c2_id,
            },
        },
        IrBlock {
            id: start_c2_id,
            label: format!("fcyc_sc2_{}", start_c2_id.0),
            insts: sc2_insts,
            term: IrTerminator::Jump(cyc_header_id),
        },
        IrBlock {
            id: after_c2_id,
            label: format!("fcyc_ac2_{}", after_c2_id.0),
            insts: ac2_insts,
            term: IrTerminator::Branch {
                cond: ac2_stag,
                then_bb: skip_all_id,
                else_bb: binade_jump_chk_id,
            },
        },
        IrBlock {
            id: binade_jump_chk_id,
            label: format!("fcyc_bjc_{}", binade_jump_chk_id.0),
            insts: bjc_insts,
            term: IrTerminator::Branch {
                cond: can_binade_jump,
                then_bb: binade_jump_id,
                else_bb: binade_outer_id,
            },
        },
        IrBlock {
            id: binade_jump_id,
            label: format!("fcyc_bj_{}", binade_jump_id.0),
            insts: bj_insts,
            term: IrTerminator::Jump(binade_outer_id),
        },
        IrBlock {
            id: skip_all_id,
            label: format!("fcyc_sa_{}", skip_all_id.0),
            insts: sa_insts,
            term: IrTerminator::Branch {
                cond: sa_ok,
                then_bb: do_skip_all_id,
                else_bb: tail_pre_id,
            },
        },
        IrBlock {
            id: do_skip_all_id,
            label: format!("fcyc_dsa_{}", do_skip_all_id.0),
            insts: dsa_insts,
            term: IrTerminator::Jump(tail_pre_id),
        },
        IrBlock {
            id: tail_pre_id,
            label: format!("fcyc_tail_pre_{}", tail_pre_id.0),
            insts: Vec::new(),
            term: IrTerminator::Jump(plan.header_id),
        },
    ]);
    for (offset, blk) in new_blocks.into_iter().enumerate() {
        func.blocks.insert(plan.header_idx + offset, blk);
    }
}

/// Safe 4x unrolling for single-body counted non-affine loops (`i < n` or `i <= n`
/// with unit increment `i = i + 1`). Preserves 2-slot pure affine loops untouched
/// so backend O(log N) affine acceleration and static step proofs stay intact.
fn unroll_counted_loops(func: &mut IrFunction, report: &mut OptimizationReport) {
    let n = func.blocks.len();
    if n < 3 {
        return;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return;
    }

    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_block.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst in &block.insts {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_block.insert(dst, Some(b_idx));
            }
            if let IrInst::ConstInt { dst, value } = *inst {
                const_ints.insert(dst, value);
            }
        }
    }

    // Find at most one qualifying natural single-body counted loop per function per call.
    struct UnrollPlan {
        preheader_idx: usize,
        header_idx: usize,
        body_idx: usize,
        counter_slot: SlotId,
        cmp_op: IrBinOp,
        limit_vreg: VReg,
        limit_const: Option<i64>,
        factor: usize,
    }

    let mut plan: Option<UnrollPlan> = None;

    'search: for header_idx in 0..n {
        let header = &func.blocks[header_idx];
        if header.id == BlockId(0) {
            continue;
        }
        let IrTerminator::Branch {
            cond,
            then_bb,
            else_bb: _,
        } = header.term
        else {
            continue;
        };
        let Some(&body_idx) = indices.get(&then_bb) else {
            continue;
        };
        if body_idx == header_idx || preds[body_idx].len() != 1 || preds[body_idx][0] != header_idx
        {
            continue;
        }
        if func.blocks[body_idx].term != IrTerminator::Jump(header.id) {
            continue;
        }
        // Header must have exactly two predecessors: body (backedge) and one unconditional preheader.
        if preds[header_idx].len() != 2 {
            continue;
        }
        let preheader_idx = if preds[header_idx][0] == body_idx {
            preds[header_idx][1]
        } else if preds[header_idx][1] == body_idx {
            preds[header_idx][0]
        } else {
            continue;
        };
        if func.blocks[preheader_idx].term != IrTerminator::Jump(header.id) {
            continue;
        }
        if !dom[preheader_idx][indices[&BlockId(0)]] || !dom[body_idx][header_idx] {
            continue;
        }

        // Parse header condition: LoadSlot(counter) + [optional ConstInt] + BinOp(Lt|Lte, counter, limit).
        let (counter_slot, cmp_op, limit_vreg, limit_const) = match header.insts.as_slice() {
            [
                IrInst::LoadSlot {
                    dst: i_reg,
                    slot: c_slot,
                },
                IrInst::BinOp {
                    dst: test,
                    op,
                    lhs,
                    rhs,
                },
            ] if *test == cond
                && *lhs == *i_reg
                && matches!(op, IrBinOp::Lt | IrBinOp::Lte) =>
            {
                let inv = def_counts.get(rhs) == Some(&1)
                    && match def_block.get(rhs) {
                        Some(None) => true,
                        Some(Some(db)) => dom[preheader_idx][*db],
                        None => false,
                    };
                if !inv {
                    continue;
                }
                (*c_slot, *op, *rhs, const_ints.get(rhs).copied())
            }
            [
                IrInst::LoadSlot {
                    dst: i_reg,
                    slot: c_slot,
                },
                IrInst::ConstInt {
                    dst: c_dst,
                    value: c_val,
                },
                IrInst::BinOp {
                    dst: test,
                    op,
                    lhs,
                    rhs,
                },
            ] if *test == cond
                && *lhs == *i_reg
                && *rhs == *c_dst
                && matches!(op, IrBinOp::Lt | IrBinOp::Lte) =>
            {
                (*c_slot, *op, *c_dst, Some(*c_val))
            }
            _ => continue,
        };

        if func.slots.get(counter_slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int)
            || is_float_vreg(&func.vreg_types, limit_vreg)
        {
            continue;
        }

        // Check body eligibility: small, pure arithmetic / const-divisor div/mod, no calls/allocs/traps,
        // and updates `counter_slot` strictly by `counter_slot + 1`.
        let body = &func.blocks[body_idx];
        if body.insts.is_empty() || body.insts.len() > 24 {
            continue;
        }
        let mut written_slots: HashSet<SlotId> = HashSet::new();
        let mut has_div_mod = false;
        let mut has_float_select = false;
        let mut has_float_op = false;
        let mut body_consts: HashMap<VReg, i64> = HashMap::new();
        let mut counter_loads: HashSet<VReg> = HashSet::new();
        let mut counter_stores = 0usize;
        let mut counter_inc_ok = false;
        let mut counter_stored_before_other = false;

        for inst in &body.insts {
            match *inst {
                IrInst::ConstInt { dst, value } => {
                    body_consts.insert(dst, value);
                }
                IrInst::Select { dst, .. } => {
                    if is_float_vreg(&func.vreg_types, dst) {
                        has_float_select = true;
                    } else {
                        continue 'search;
                    }
                }
                IrInst::ConstFloat { .. }
                | IrInst::ConstBool { .. }
                | IrInst::Copy { .. }
                | IrInst::UnaryOp { .. }
                | IrInst::Clamp { .. }
                | IrInst::PercentRound { .. }
                | IrInst::Nop => {}
                IrInst::LoadSlot { dst, slot } => {
                    if slot == counter_slot {
                        if counter_stores > 0 {
                            counter_stored_before_other = true;
                        }
                        counter_loads.insert(dst);
                    }
                }
                IrInst::StoreSlot { slot, val } => {
                    written_slots.insert(slot);
                    if slot == counter_slot {
                        counter_stores += 1;
                        // Verify `val` is `counter_load + 1`!
                        counter_inc_ok = body.insts.iter().any(|cand| {
                            if let IrInst::BinOp {
                                dst,
                                op: IrBinOp::Add,
                                lhs,
                                rhs,
                            } = *cand
                                && dst == val
                            {
                                (counter_loads.contains(&lhs)
                                    && body_consts
                                        .get(&rhs)
                                        .or_else(|| const_ints.get(&rhs))
                                        == Some(&1))
                                    || (counter_loads.contains(&rhs)
                                        && body_consts
                                            .get(&lhs)
                                            .or_else(|| const_ints.get(&lhs))
                                            == Some(&1))
                            } else {
                                false
                            }
                        });
                    }
                }
                IrInst::BinOp { op, lhs, rhs, .. } => {
                    if is_float_vreg(&func.vreg_types, lhs) || is_float_vreg(&func.vreg_types, rhs) {
                        has_float_op = true;
                        if op == IrBinOp::Mod {
                            continue 'search;
                        }
                    } else if matches!(op, IrBinOp::Div | IrBinOp::Mod) {
                        let d = body_consts.get(&rhs).or_else(|| const_ints.get(&rhs)).copied();
                        // Only safe without trapping if divisor is a non-zero constant != -1
                        // (eliminating both divide-by-zero and i64::MIN / -1 overflow traps).
                        if !matches!(d, Some(v) if v != 0 && v != -1) {
                            continue 'search;
                        }
                        has_div_mod = true;
                    }
                }
                _ => continue 'search,
            }
        }

        if counter_stores != 1 || !counter_inc_ok || counter_stored_before_other {
            continue;
        }
        // Unroll constant-divisor div/mod loops 4x (hiding divider latency), compact
        // float-select loops 2x, or compact pure scalar float loops 4x (eliminating 75%
        // of loop branch/counter overhead with bit-exact IEEE-754 order) when <= 3 slots.
        let factor = if has_div_mod && written_slots.len() <= 3 {
            4
        } else if !has_div_mod
            && has_float_select
            && written_slots.len() <= 3
            && body.insts.len() <= 18
        {
            2
        } else if !has_div_mod
            && has_float_op
            && written_slots.len() <= 3
            && body.insts.len() <= 18
        {
            4
        } else {
            continue;
        };
        // Ensure no body VReg is used outside `body` itself.
        let body_defs: HashSet<VReg> = body.insts.iter().filter_map(IrInst::dst).collect();
        let used_outside = func.blocks.iter().enumerate().any(|(bi, blk)| {
            if bi == body_idx {
                return false;
            }
            blk.insts
                .iter()
                .any(|inst| inst_operands_readonly(inst).iter().any(|r| body_defs.contains(r)))
                || match blk.term {
                    IrTerminator::Branch { cond, .. } => body_defs.contains(&cond),
                    IrTerminator::Return(Some(r)) => body_defs.contains(&r),
                    _ => false,
                }
        });
        if used_outside {
            continue;
        }

        let step = (factor - 1) as i64;
        // Check static constant limit validity before committing.
        if let Some(c) = limit_const {
            let valid = match cmp_op {
                IrBinOp::Lt => c >= factor as i64,
                IrBinOp::Lte => (step..i64::MAX).contains(&c),
                _ => false,
            };
            if !valid {
                continue;
            }
        }

        plan = Some(UnrollPlan {
            preheader_idx,
            header_idx,
            body_idx,
            counter_slot,
            cmp_op,
            limit_vreg,
            limit_const,
            factor,
        });
        break;
    }

    let Some(plan) = plan else {
        return;
    };

    let step = (plan.factor - 1) as i64;
    let header_id = func.blocks[plan.header_idx].id;
    let body_insts = func.blocks[plan.body_idx].insts.clone();
    let orig_vreg_types = func.vreg_types.clone();

    let mut next_block_num = func.blocks.iter().map(|b| b.id.0).max().unwrap_or(0) + 1;
    let mut alloc_block = || {
        let id = BlockId(next_block_num);
        next_block_num += 1;
        id
    };
    let fast_header_id = alloc_block();
    let fast_body_id = alloc_block();

    // Allocate fast_limit in preheader + overflow-free guard jumping to fast_header_id or header_id.
    let mut alloc_vreg = |ty: IrType| -> VReg {
        let r = VReg(func.vreg_types.len() as u32);
        func.vreg_types.push(ty);
        r
    };

    let fast_limit = if let Some(c) = plan.limit_const {
        let fl = alloc_vreg(IrType::Int);
        func.blocks[plan.preheader_idx].insts.push(IrInst::ConstInt {
            dst: fl,
            value: c - step,
        });
        func.blocks[plan.preheader_idx].term = IrTerminator::Jump(fast_header_id);
        fl
    } else {
        let c_step = alloc_vreg(IrType::Int);
        let ok_lo = alloc_vreg(IrType::Bool);
        let fl = alloc_vreg(IrType::Int);
        let pre = &mut func.blocks[plan.preheader_idx];
        pre.insts.push(IrInst::ConstInt {
            dst: c_step,
            value: step,
        });
        pre.insts.push(IrInst::BinOp {
            dst: ok_lo,
            op: if plan.cmp_op == IrBinOp::Lt {
                IrBinOp::Gt
            } else {
                IrBinOp::Gte
            },
            lhs: plan.limit_vreg,
            rhs: c_step,
        });
        let guard = if plan.cmp_op == IrBinOp::Lte {
            let cmax = alloc_vreg(IrType::Int);
            let ok_hi = alloc_vreg(IrType::Bool);
            let both = alloc_vreg(IrType::Bool);
            pre.insts.push(IrInst::ConstInt {
                dst: cmax,
                value: i64::MAX,
            });
            pre.insts.push(IrInst::BinOp {
                dst: ok_hi,
                op: IrBinOp::Lt,
                lhs: plan.limit_vreg,
                rhs: cmax,
            });
            pre.insts.push(IrInst::BinOp {
                dst: both,
                op: IrBinOp::And,
                lhs: ok_lo,
                rhs: ok_hi,
            });
            both
        } else {
            ok_lo
        };
        pre.insts.push(IrInst::BinOp {
            dst: fl,
            op: IrBinOp::Sub,
            lhs: plan.limit_vreg,
            rhs: c_step,
        });
        pre.term = IrTerminator::Branch {
            cond: guard,
            then_bb: fast_header_id,
            else_bb: header_id,
        };
        fl
    };

    // Build fast_header: `if counter < fast_limit { fast_body } else { header }`.
    let fi = alloc_vreg(IrType::Int);
    let fcond = alloc_vreg(IrType::Bool);
    let fast_header = IrBlock {
        id: fast_header_id,
        label: format!("unroll_head_{}", fast_header_id.0),
        insts: vec![
            IrInst::LoadSlot {
                dst: fi,
                slot: plan.counter_slot,
            },
            IrInst::BinOp {
                dst: fcond,
                op: plan.cmp_op,
                lhs: fi,
                rhs: fast_limit,
            },
        ],
        term: IrTerminator::Branch {
            cond: fcond,
            then_bb: fast_body_id,
            else_bb: header_id,
        },
    };

    // Build fast_body: `plan.factor` remapped copies of `body_insts`.
    let mut unrolled_insts = Vec::with_capacity(body_insts.len() * plan.factor);
    for _ in 0..plan.factor {
        let mut vmap: HashMap<VReg, VReg> = HashMap::new();
        for inst in &body_insts {
            if let Some(dst) = inst.dst() {
                let ty = orig_vreg_types
                    .get(dst.0 as usize)
                    .copied()
                    .unwrap_or(IrType::Int);
                vmap.insert(dst, alloc_vreg(ty));
            }
        }
        for inst in &body_insts {
            unrolled_insts.push(remap_inst(
                inst,
                &mut |r| vmap.get(&r).copied().unwrap_or(r),
                &mut |s| s,
            ));
        }
    }
    let fast_body = IrBlock {
        id: fast_body_id,
        label: format!("unroll_body_{}", fast_body_id.0),
        insts: unrolled_insts,
        term: IrTerminator::Jump(fast_header_id),
    };

    // Insert [fast_header, fast_body] right before `header_idx` to preserve fallthrough
    // and clean structured loop layout across x86_64, AArch64, and Wasm!
    func.blocks.insert(plan.header_idx, fast_body);
    func.blocks.insert(plan.header_idx, fast_header);
    report.loops_unrolled += 1;
}

/// Loop rotation: converts top-tested `while` loops into bottom-tested `do-while`
/// loops with a preheader entry guard. Eliminates the unconditional back-edge `jmp`
/// and allows `simplify` to forward the updated counter directly into the latch test.
fn rotate_counted_loops(func: &mut IrFunction, report: &mut OptimizationReport) {
    for _ in 0..16 {
        if !rotate_one_loop(func, report) {
            break;
        }
    }
}

fn rotate_one_loop(func: &mut IrFunction, report: &mut OptimizationReport) -> bool {
    let n = func.blocks.len();
    if n < 3 {
        return false;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return false;
    }

    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    struct RotatePlan {
        header_idx: usize,
        cond: VReg,
        then_bb: BlockId,
        else_bb: BlockId,
        back_edges: Vec<usize>,
    }

    let mut plan: Option<RotatePlan> = None;

    for header_idx in 0..n {
        let header = &func.blocks[header_idx];
        if header.id == BlockId(0) {
            continue;
        }
        let IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        } = header.term
        else {
            continue;
        };
        if then_bb == else_bb || then_bb == header.id || else_bb == header.id {
            continue;
        }
        let (Some(&then_idx), Some(&else_idx)) = (indices.get(&then_bb), indices.get(&else_bb))
        else {
            continue;
        };

        // Partition predecessors into outside entries and loop back-edges.
        let mut entries = Vec::new();
        let mut back_edges = Vec::new();
        for &p_idx in &preds[header_idx] {
            if dom[p_idx][header_idx] {
                back_edges.push(p_idx);
            } else {
                entries.push(p_idx);
            }
        }
        if entries.is_empty() || back_edges.is_empty() || back_edges.len() > 4 {
            continue;
        }
        if !back_edges
            .iter()
            .all(|&l| func.blocks[l].term == IrTerminator::Jump(header.id))
        {
            continue;
        }

        // Identify the unique loop-body entry branch (`body_idx`) vs exit branch (`exit_idx`).
        let then_is_body = back_edges.iter().all(|&l| dom[l][then_idx])
            && back_edges.iter().all(|&l| !dom[l][else_idx]);
        let else_is_body = back_edges.iter().all(|&l| dom[l][else_idx])
            && back_edges.iter().all(|&l| !dom[l][then_idx]);
        let body_idx = if then_is_body && !else_is_body {
            then_idx
        } else if else_is_body && !then_is_body {
            else_idx
        } else {
            continue;
        };

        // Body entry must only be entered from `header` (no irreducible loops) and must
        // appear at or before every latch so backend lexical loop detection stays exact.
        if preds[body_idx].len() != 1
            || preds[body_idx][0] != header_idx
            || !back_edges.iter().all(|&l| body_idx <= l)
        {
            continue;
        }

        // Verify header instructions are compact, pure, trap-free, and local to `header`.
        let mut non_nop = 0usize;
        let mut header_defs = HashSet::new();
        let mut header_ok = true;
        for inst in &header.insts {
            if matches!(inst, IrInst::Nop) {
                continue;
            }
            non_nop += 1;
            if non_nop > 8 {
                header_ok = false;
                break;
            }
            if let Some(dst) = inst.dst() {
                header_defs.insert(dst);
            }
            match *inst {
                IrInst::LoadSlot { .. }
                | IrInst::ConstInt { .. }
                | IrInst::ConstFloat { .. }
                | IrInst::ConstBool { .. }
                | IrInst::Copy { .. }
                | IrInst::UnaryOp { .. } => {}
                IrInst::BinOp { op, lhs, rhs, .. } => {
                    if matches!(op, IrBinOp::Div | IrBinOp::Mod)
                        && (!is_float_vreg(&func.vreg_types, lhs)
                            && !is_float_vreg(&func.vreg_types, rhs)
                            || op != IrBinOp::Div)
                    {
                        header_ok = false;
                        break;
                    }
                }
                _ => {
                    header_ok = false;
                    break;
                }
            }
        }
        if !header_ok || header_defs.is_empty() {
            continue;
        }

        // Ensure no VReg defined in `header` is referenced outside `header`.
        let used_outside = func.blocks.iter().enumerate().any(|(bi, blk)| {
            if bi == header_idx {
                return false;
            }
            blk.insts
                .iter()
                .any(|inst| inst_operands_readonly(inst).iter().any(|r| header_defs.contains(r)))
                || match blk.term {
                    IrTerminator::Branch { cond: c, .. } => header_defs.contains(&c),
                    IrTerminator::Return(Some(r)) => header_defs.contains(&r),
                    _ => false,
                }
        });
        if used_outside {
            continue;
        }

        plan = Some(RotatePlan {
            header_idx,
            cond,
            then_bb,
            else_bb,
            back_edges,
        });
        break;
    }

    let Some(plan) = plan else {
        return false;
    };

    let header_insts = func.blocks[plan.header_idx].insts.clone();
    let orig_vreg_types = func.vreg_types.clone();

    for latch_idx in plan.back_edges {
        let mut vmap: HashMap<VReg, VReg> = HashMap::new();
        for inst in &header_insts {
            if let Some(dst) = inst.dst() {
                let ty = orig_vreg_types
                    .get(dst.0 as usize)
                    .copied()
                    .unwrap_or(IrType::Int);
                let fresh = VReg(func.vreg_types.len() as u32);
                func.vreg_types.push(ty);
                vmap.insert(dst, fresh);
            }
        }
        let mut cloned = Vec::with_capacity(header_insts.len());
        for inst in &header_insts {
            if !matches!(inst, IrInst::Nop) {
                cloned.push(remap_inst(
                    inst,
                    &mut |r| vmap.get(&r).copied().unwrap_or(r),
                    &mut |s| s,
                ));
            }
        }
        let latch_cond = vmap.get(&plan.cond).copied().unwrap_or(plan.cond);
        func.blocks[latch_idx].insts.extend(cloned);
        func.blocks[latch_idx].term = IrTerminator::Branch {
            cond: latch_cond,
            then_bb: plan.then_bb,
            else_bb: plan.else_bb,
        };
    }

    report.loops_rotated += 1;
    true
}

/// Compare return values and trap behavior on the original contract's input
/// domain. Unsupported functions and inconclusive proofs return `Skipped`.
pub fn validate_translation(
    before: &IrProgram,
    after: &IrProgram,
    solver: SolverMode,
) -> Vec<TranslationValidationOutcome> {
    let functions: HashMap<_, _> = after.functions.iter().map(|f| (f.id, f)).collect();
    before
        .functions
        .iter()
        .filter_map(|source| {
            let target = functions.get(&source.id)?;
            let verdict = validate_function(before, after, source, target, solver)
                .unwrap_or_else(|reason| TranslationValidationVerdict::Skipped(reason.into()));
            Some(TranslationValidationOutcome {
                function: source.name.clone(),
                verdict,
            })
        })
        .collect()
}

fn validate_function(
    before: &IrProgram,
    after: &IrProgram,
    source: &IrFunction,
    target: &IrFunction,
    solver: SolverMode,
) -> Result<TranslationValidationVerdict, &'static str> {
    use TranslationValidationVerdict::*;
    for f in [source, target] {
        if f.is_handler_thunk || !f.hints.is_pure {
            return Err("handler or impure function");
        }
        if !matches!(f.return_type, IrType::Int | IrType::Bool)
            || f.params
                .iter()
                .any(|(_, ty)| !matches!(ty, IrType::Int | IrType::Bool))
        {
            return Err("only integer and boolean signatures are supported");
        }
        if f.params.len() != f.param_vregs.len() {
            return Err("missing parameter register");
        }
    }
    if source.return_type != target.return_type
        || !source
            .params
            .iter()
            .map(|p| p.1)
            .eq(target.params.iter().map(|p| p.1))
    {
        return Err("different function signatures");
    }
    let mut context = assumptions(source);
    let a = execute(before, source, source, &mut context)?;
    let b = execute(after, target, source, &mut context)?;
    if a.returns == b.returns && a.value == b.value {
        return Ok(ProvedEquivalent);
    }
    let equal = match (a.value, b.value) {
        (ExecValue::Int(av), ExecValue::Int(bv)) => Formula::Eq(av, bv),
        (ExecValue::Bool(af), ExecValue::Bool(bf)) => Formula::Iff(af.into(), bf.into()),
        _ => return Err("different function signatures"),
    };
    let goal = Formula::And(vec![
        Formula::Iff(a.returns.clone().into(), b.returns.into()),
        Formula::Implies(a.returns.into(), equal.into()),
    ]);
    Ok(
        match prove_valid(&context.facts, &goal, &source.hints.vars, solver) {
            ProofResult::Proved => ProvedEquivalent,
            ProofResult::Disproved(mut model) => {
                model.values.retain(|name, _| !name.starts_with("$ir"));
                Mismatch(format!("counterexample {{{}}}", model.format_inline()))
            }
            ProofResult::Unknown(reason) => Skipped(reason),
        },
    )
}

#[derive(Clone, PartialEq, Eq)]
enum ExecValue {
    Int(Term),
    Bool(Formula),
}

// A trap has no observable return value. Compare the domains of successful
// execution too, so deleting a check cannot silently introduce a new result.
struct Execution {
    returns: Formula,
    value: ExecValue,
    depth: u8,
}

fn execute(
    program: &IrProgram,
    func: &IrFunction,
    source: &IrFunction,
    context: &mut Context,
) -> Result<Execution, &'static str> {
    let mut call_stack = vec![func.id];
    let mut executor = Executor {
        program,
        func,
        context,
        indices: block_indices(func),
        active: HashSet::new(),
        call_stack: &mut call_stack,
        remaining: 4096,
    };
    executor.block(BlockId(0), State::inputs(func, source))
}

struct Executor<'a> {
    program: &'a IrProgram,
    func: &'a IrFunction,
    context: &'a mut Context,
    indices: HashMap<BlockId, usize>,
    active: HashSet<BlockId>,
    call_stack: &'a mut Vec<FuncId>,
    remaining: usize,
}

impl Executor<'_> {
    fn block(&mut self, id: BlockId, mut state: State) -> Result<Execution, &'static str> {
        if !self.active.insert(id) {
            return Err("loop");
        }
        if self.active.len() > 128 || self.remaining == 0 {
            return Err("symbolic execution limit");
        }
        self.remaining -= 1;
        let block = &self.func.blocks[*self.indices.get(&id).ok_or("missing block")?];
        let mut guards = Vec::new();
        for inst in &block.insts {
            match *inst {
                IrInst::AssertNonZero { .. } => {
                    guards.push(state.check(inst).ok_or("unknown assertion operand")?);
                    continue;
                }
                IrInst::BinOp {
                    op: op @ (IrBinOp::Div | IrBinOp::Mod),
                    lhs,
                    rhs,
                    ..
                } if !is_float_vreg(&self.func.vreg_types, lhs)
                    && !is_float_vreg(&self.func.vreg_types, rhs) =>
                {
                    let divisor = state.int(rhs).ok_or("unknown divisor")?;
                    guards.push(Formula::Neq(divisor.clone(), ZERO));
                    if op == IrBinOp::Div {
                        guards.push(Formula::Or(vec![
                            Formula::Neq(state.int(lhs).ok_or("unknown dividend")?, MIN),
                            Formula::Neq(divisor, Term::IntConst(-1)),
                        ]));
                    }
                }
                IrInst::Call {
                    dst,
                    func: callee_id,
                    ref args,
                } => {
                    let callee = self
                        .program
                        .functions
                        .iter()
                        .find(|f| f.id == callee_id)
                        .ok_or("unknown callee")?;
                    if callee.is_handler_thunk || !callee.hints.is_pure {
                        return Err("impure callee");
                    }
                    if !matches!(callee.return_type, IrType::Int | IrType::Bool)
                        || callee.params.len() != callee.param_vregs.len()
                        || callee.param_vregs.len() != args.len()
                    {
                        return Err("unsupported callee signature");
                    }
                    if self.call_stack.contains(&callee_id) {
                        return Err("recursive call");
                    }
                    if self.call_stack.len() >= 8 {
                        return Err("call depth limit");
                    }
                    let mut callee_state = State::default();
                    for ((&p_reg, (_, p_ty)), &arg_reg) in callee
                        .param_vregs
                        .iter()
                        .zip(&callee.params)
                        .zip(args)
                    {
                        let val = match p_ty {
                            IrType::Int => {
                                Value::Int(state.int(arg_reg).ok_or("unknown integer argument")?)
                            }
                            IrType::Bool => Value::Bool(
                                state.boolean(arg_reg).ok_or("unknown boolean argument")?,
                            ),
                            _ => return Err("unsupported callee parameter type"),
                        };
                        callee_state.regs.insert(p_reg, val);
                        callee_state
                            .depth
                            .insert(p_reg, state.depth.get(&arg_reg).copied().unwrap_or(0));
                    }
                    self.call_stack.push(callee_id);
                    let callee_exec = {
                        let mut sub = Executor {
                            program: self.program,
                            func: callee,
                            context: self.context,
                            indices: block_indices(callee),
                            active: HashSet::new(),
                            call_stack: self.call_stack,
                            remaining: self.remaining,
                        };
                        let res = sub.block(BlockId(0), callee_state);
                        self.remaining = sub.remaining;
                        res
                    };
                    self.call_stack.pop();
                    let callee_exec = callee_exec?;
                    if callee_exec.returns != Formula::True {
                        guards.push(callee_exec.returns);
                    }
                    if let Some(dst) = dst {
                        let val = match callee_exec.value {
                            ExecValue::Int(t) => Value::Int(t),
                            ExecValue::Bool(f) => Value::Bool(f),
                        };
                        state.regs.remove(&dst);
                        if callee_exec.depth >= 3 {
                            state.regs.insert(dst, self.context.bind(val));
                            state.depth.insert(dst, 0);
                        } else {
                            state.regs.insert(dst, val);
                            state.depth.insert(dst, callee_exec.depth);
                        }
                    }
                    continue;
                }
                IrInst::ListNew { .. } | IrInst::ListLen { .. } => return Err("list operation"),
                _ => {}
            }
            state
                .step(inst, &self.func.vreg_types, self.context)
                .ok_or("unsupported instruction or unknown operand")?;
        }
        let mut result = match block.term {
            IrTerminator::Jump(next) => self.block(next, state)?,
            IrTerminator::Branch {
                cond,
                then_bb,
                else_bb,
            } => {
                let condition = state.boolean(cond).ok_or("unknown branch condition")?;
                let yes = self.block(then_bb, state.clone())?;
                let no = self.block(else_bb, state)?;
                let returns = if yes.returns == no.returns {
                    yes.returns
                } else {
                    Formula::And(vec![
                        Formula::Implies(condition.clone().into(), yes.returns.into()),
                        Formula::Implies(
                            Formula::Not(condition.clone().into()).into(),
                            no.returns.into(),
                        ),
                    ])
                };
                let value = match (yes.value, no.value) {
                    (ExecValue::Int(y), ExecValue::Int(n)) => {
                        if y == n {
                            ExecValue::Int(y)
                        } else {
                            ExecValue::Int(Term::Ite(condition.into(), y.into(), n.into()))
                        }
                    }
                    (ExecValue::Bool(y), ExecValue::Bool(n)) => {
                        if y == n {
                            ExecValue::Bool(y)
                        } else {
                            ExecValue::Bool(Formula::And(vec![
                                Formula::Implies(condition.clone().into(), y.into()),
                                Formula::Implies(
                                    Formula::Not(condition.into()).into(),
                                    n.into(),
                                ),
                            ]))
                        }
                    }
                    _ => return Err("mismatched branch return types"),
                };
                Execution {
                    returns,
                    value,
                    depth: 1u8.saturating_add(yes.depth.max(no.depth)),
                }
            }
            IrTerminator::Return(Some(reg)) => {
                let value = match self.func.return_type {
                    IrType::Int => ExecValue::Int(state.int(reg).ok_or("unknown integer result")?),
                    IrType::Bool => {
                        ExecValue::Bool(state.boolean(reg).ok_or("unknown boolean result")?)
                    }
                    _ => return Err("unsupported return type"),
                };
                Execution {
                    returns: Formula::True,
                    value,
                    depth: state.depth.get(&reg).copied().unwrap_or(0),
                }
            }
            IrTerminator::Return(None) => return Err("void return"),
            IrTerminator::Trap(_) => Execution {
                returns: Formula::False,
                value: match self.func.return_type {
                    IrType::Bool => ExecValue::Bool(Formula::False),
                    _ => ExecValue::Int(ZERO),
                },
                depth: 0,
            },
        };
        if !guards.is_empty() {
            guards.push(result.returns);
            result.returns = Formula::And(guards);
        }
        self.active.remove(&id);
        Ok(result)
    }
}

#[derive(Clone)]
struct KnownCapInfo {
    alloc_blk: usize,
    methods: Vec<(FuncId, Vec<VReg>)>,
}

/// Computes single-definition `AllocCap` origins per VReg in `func`, propagating through
/// `Copy` and single-write dominating `StoreSlot`/`LoadSlot`.
fn collect_known_caps(func: &IrFunction) -> (Vec<Vec<bool>>, HashMap<VReg, KnownCapInfo>) {
    let n = func.blocks.len();
    if n == 0 {
        return (Vec::new(), HashMap::new());
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return (Vec::new(), HashMap::new());
    }
    let mut preds = vec![Vec::new(); n];
    for (bi, blk) in func.blocks.iter().enumerate() {
        for succ in successors(&blk.term) {
            if let Some(&si) = indices.get(&succ) {
                preds[si].push(bi);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_blk: HashMap<VReg, Option<usize>> = HashMap::new();
    let mut slot_store_counts: HashMap<SlotId, usize> = HashMap::new();
    let mut known: HashMap<VReg, KnownCapInfo> = HashMap::new();

    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_blk.insert(p, None);
    }
    for (bi, blk) in func.blocks.iter().enumerate() {
        for inst in &blk.insts {
            if let Some(d) = inst.dst() {
                *def_counts.entry(d).or_insert(0) += 1;
                def_blk.insert(d, Some(bi));
            }
            if let IrInst::StoreSlot { slot, .. } = *inst {
                *slot_store_counts.entry(slot).or_insert(0) += 1;
            }
        }
    }
    for (bi, blk) in func.blocks.iter().enumerate() {
        for inst in &blk.insts {
            if let IrInst::AllocCap { dst, methods } = inst
                && def_counts.get(dst) == Some(&1)
                && methods.iter().all(|(_, caps)| {
                    caps.iter().all(|c| {
                        def_counts.get(c) == Some(&1)
                            && match def_blk.get(c) {
                                Some(None) => true,
                                Some(Some(db)) => dom[bi][*db],
                                None => false,
                            }
                    })
                })
            {
                known.insert(
                    *dst,
                    KnownCapInfo {
                        alloc_blk: bi,
                        methods: methods.clone(),
                    },
                );
            }
        }
    }

    let mut slot_cap: HashMap<SlotId, (usize, KnownCapInfo)> = HashMap::new();
    for _ in 0..8 {
        let mut changed = false;
        for (bi, blk) in func.blocks.iter().enumerate() {
            for inst in &blk.insts {
                match *inst {
                    IrInst::Copy { dst, src }
                        if def_counts.get(&dst) == Some(&1) && !known.contains_key(&dst) =>
                    {
                        if let Some(info) = known.get(&src).cloned()
                            && dom[bi][info.alloc_blk]
                        {
                            known.insert(dst, info);
                            changed = true;
                        }
                    }
                    IrInst::StoreSlot { slot, val }
                        if slot_store_counts.get(&slot) == Some(&1)
                            && !slot_cap.contains_key(&slot) =>
                    {
                        if let Some(info) = known.get(&val).cloned()
                            && dom[bi][info.alloc_blk]
                        {
                            slot_cap.insert(slot, (bi, info));
                            changed = true;
                        }
                    }
                    IrInst::LoadSlot { dst, slot }
                        if def_counts.get(&dst) == Some(&1) && !known.contains_key(&dst) =>
                    {
                        if let Some((store_blk, info)) = slot_cap.get(&slot)
                            && dom[bi][*store_blk]
                        {
                            known.insert(dst, info.clone());
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }
    (dom, known)
}

/// Returns the set of all VRegs in `func` that alias `param` via `Copy` or single-write
/// dominating `StoreSlot`/`LoadSlot`, plus whether any `CallCap` uses one of them.
fn collect_param_aliases(func: &IrFunction, param: VReg) -> (HashSet<VReg>, bool) {
    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut slot_store_counts: HashMap<SlotId, usize> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
    }
    for blk in &func.blocks {
        for inst in &blk.insts {
            if let Some(d) = inst.dst() {
                *def_counts.entry(d).or_insert(0) += 1;
            }
            if let IrInst::StoreSlot { slot, .. } = *inst {
                *slot_store_counts.entry(slot).or_insert(0) += 1;
            }
        }
    }
    let mut aliases = HashSet::from([param]);
    let mut slot_aliases = HashSet::new();
    for _ in 0..8 {
        let mut changed = false;
        for blk in &func.blocks {
            for inst in &blk.insts {
                match *inst {
                    IrInst::Copy { dst, src }
                        if def_counts.get(&dst) == Some(&1) && aliases.contains(&src) =>
                    {
                        changed |= aliases.insert(dst);
                    }
                    IrInst::StoreSlot { slot, val }
                        if slot_store_counts.get(&slot) == Some(&1) && aliases.contains(&val) =>
                    {
                        changed |= slot_aliases.insert(slot);
                    }
                    IrInst::LoadSlot { dst, slot }
                        if def_counts.get(&dst) == Some(&1) && slot_aliases.contains(&slot) =>
                    {
                        changed |= aliases.insert(dst);
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }
    let has_call_cap = func.blocks.iter().any(|b| {
        b.insts.iter().any(|i| {
            matches!(i, IrInst::CallCap { cap, .. } if aliases.contains(cap))
        })
    });
    (aliases, has_call_cap)
}

/// Phase 1.5: compile-time `provide` capability monomorphization / devirtualization.
fn specialize_capabilities(program: &mut IrProgram, report: &mut OptimizationReport) {
    const MAX_SPEC_FUNCTIONS: usize = 16;

    // Step A: intra-function devirtualization of `CallCap` over known dominating `AllocCap`.
    for func in &mut program.functions {
        let (dom, known) = collect_known_caps(func);
        if known.is_empty() {
            continue;
        }
        for bi in 0..func.blocks.len() {
            let old = std::mem::take(&mut func.blocks[bi].insts);
            let mut new_insts = Vec::with_capacity(old.len());
            for inst in old {
                if let IrInst::CallCap {
                    dst,
                    cap,
                    method_idx,
                    args,
                } = &inst
                    && let Some(info) = known.get(cap)
                    && dom[bi][info.alloc_blk]
                    && let Some((thunk_id, captures)) = info.methods.get(*method_idx as usize)
                {
                    let env_v = fresh_vreg(func, IrType::Ptr);
                    if captures.is_empty() {
                        new_insts.push(IrInst::ConstInt {
                            dst: env_v,
                            value: 0,
                        });
                    } else {
                        new_insts.push(IrInst::AllocRecord {
                            dst: env_v,
                            fields: captures.clone(),
                        });
                    }
                    let mut call_args = Vec::with_capacity(1 + args.len());
                    call_args.push(env_v);
                    call_args.extend_from_slice(args);
                    new_insts.push(IrInst::Call {
                        dst: *dst,
                        func: *thunk_id,
                        args: call_args,
                    });
                    report.capabilities_specialized += 1;
                } else {
                    new_insts.push(inst);
                }
            }
            func.blocks[bi].insts = new_insts;
        }
    }

    // Step B: inter-procedural specialization of callees receiving known `AllocCap` arguments.
    #[derive(Hash, PartialEq, Eq, Clone)]
    struct SpecKey {
        callee: FuncId,
        bound: Vec<(usize, Vec<(FuncId, Vec<IrType>)>)>,
    }

    let mut spec_cache: HashMap<SpecKey, FuncId> = HashMap::new();
    let orig_fn_count = program.functions.len();

    for caller_idx in 0..orig_fn_count {
        let (dom, known) = collect_known_caps(&program.functions[caller_idx]);
        if known.is_empty() {
            continue;
        }
        let caller_id = program.functions[caller_idx].id;
        let caller_vreg_types = program.functions[caller_idx].vreg_types.clone();

        struct CallSite {
            bi: usize,
            ii: usize,
            callee: FuncId,
            bound: Vec<(usize, Vec<(FuncId, Vec<VReg>)>)>,
        }
        let mut sites = Vec::new();
        for (bi, blk) in program.functions[caller_idx].blocks.iter().enumerate() {
            for (ii, inst) in blk.insts.iter().enumerate() {
                let IrInst::Call {
                    func: callee_id,
                    args,
                    ..
                } = inst
                else {
                    continue;
                };
                if *callee_id == caller_id {
                    continue;
                }
                let callee = &program.functions[callee_id.0 as usize];
                if callee.is_handler_thunk
                    || callee.blocks.len() > 48
                    || callee.params.len() != callee.param_vregs.len()
                    || args.len() != callee.param_vregs.len()
                {
                    continue;
                }
                let mut bound = Vec::new();
                for (p, arg) in args.iter().enumerate() {
                    if let Some(info) = known.get(arg)
                        && dom[bi][info.alloc_blk]
                    {
                        let (_, has_cap_call) =
                            collect_param_aliases(callee, callee.param_vregs[p]);
                        if has_cap_call {
                            bound.push((p, info.methods.clone()));
                        }
                    }
                }
                if !bound.is_empty() {
                    sites.push(CallSite {
                        bi,
                        ii,
                        callee: *callee_id,
                        bound,
                    });
                }
            }
        }

        for site in sites {
            let key = SpecKey {
                callee: site.callee,
                bound: site
                    .bound
                    .iter()
                    .map(|(p, ms)| {
                        let sig = ms
                            .iter()
                            .map(|(fid, caps)| {
                                let tys = caps
                                    .iter()
                                    .map(|c| {
                                        caller_vreg_types
                                            .get(c.0 as usize)
                                            .copied()
                                            .unwrap_or(IrType::Int)
                                    })
                                    .collect();
                                (*fid, tys)
                            })
                            .collect();
                        (*p, sig)
                    })
                    .collect(),
            };

            let spec_id = if let Some(&existing) = spec_cache.get(&key) {
                existing
            } else {
                if spec_cache.len() >= MAX_SPEC_FUNCTIONS {
                    continue;
                }
                let new_id = FuncId(program.functions.len() as u32);
                let mut spec = program.functions[site.callee.0 as usize].clone();
                spec.id = new_id;
                spec.name = format!("{}__capspec{}", spec.name, new_id.0);

                let mut rewrite_entries: Vec<(HashSet<VReg>, Vec<(FuncId, Vec<VReg>)>)> = Vec::new();
                for (p, ms) in &key.bound {
                    let (aliases, _) = collect_param_aliases(&spec, spec.param_vregs[*p]);
                    let mut method_caps = Vec::with_capacity(ms.len());
                    for (m_idx, (thunk_id, cap_tys)) in ms.iter().enumerate() {
                        let mut cap_vregs = Vec::with_capacity(cap_tys.len());
                        for (c_idx, &cty) in cap_tys.iter().enumerate() {
                            let pv = fresh_vreg(&mut spec, cty);
                            spec.params
                                .push((format!("__cap_env_{}_{}_{}", p, m_idx, c_idx), cty));
                            spec.param_vregs.push(pv);
                            cap_vregs.push(pv);
                        }
                        method_caps.push((*thunk_id, cap_vregs));
                    }
                    rewrite_entries.push((aliases, method_caps));
                }

                for bi in 0..spec.blocks.len() {
                    let old = std::mem::take(&mut spec.blocks[bi].insts);
                    let mut new_insts = Vec::with_capacity(old.len());
                    for inst in old {
                        let mut rewritten = None;
                        if let IrInst::CallCap {
                            dst,
                            cap,
                            method_idx,
                            args,
                        } = &inst
                        {
                            for (aliases, methods) in &rewrite_entries {
                                if aliases.contains(cap)
                                    && let Some((thunk_id, cap_vregs)) =
                                        methods.get(*method_idx as usize)
                                {
                                    rewritten =
                                        Some((*dst, *thunk_id, cap_vregs.clone(), args.clone()));
                                    break;
                                }
                            }
                        }
                        if let Some((dst, thunk_id, cap_vregs, orig_args)) = rewritten {
                            let env_v = fresh_vreg(&mut spec, IrType::Ptr);
                            if cap_vregs.is_empty() {
                                new_insts.push(IrInst::ConstInt {
                                    dst: env_v,
                                    value: 0,
                                });
                            } else {
                                new_insts.push(IrInst::AllocRecord {
                                    dst: env_v,
                                    fields: cap_vregs,
                                });
                            }
                            let mut call_args = Vec::with_capacity(1 + orig_args.len());
                            call_args.push(env_v);
                            call_args.extend(orig_args);
                            new_insts.push(IrInst::Call {
                                dst,
                                func: thunk_id,
                                args: call_args,
                            });
                        } else {
                            new_insts.push(inst);
                        }
                    }
                    spec.blocks[bi].insts = new_insts;
                }

                program.functions.push(spec);
                spec_cache.insert(key, new_id);
                new_id
            };

            if let IrInst::Call {
                ref mut func,
                ref mut args,
                ..
            } = program.functions[caller_idx].blocks[site.bi].insts[site.ii]
            {
                *func = spec_id;
                for (_, ms) in &site.bound {
                    for (_, caps) in ms {
                        args.extend_from_slice(caps);
                    }
                }
                report.capabilities_specialized += 1;
            }
        }
    }
}

/// Phase 2.5: Algebraic string-compare fusion.
fn fuse_string_compares(program: &mut IrProgram, report: &mut OptimizationReport) {
    let mut intern: HashMap<String, u32> = program
        .strings
        .iter()
        .enumerate()
        .map(|(i, s)| (s.clone(), i as u32))
        .collect();
    let intern_str =
        |text: String, strings: &mut Vec<String>, map: &mut HashMap<String, u32>| -> u32 {
            if let Some(&id) = map.get(&text) {
                return id;
            }
            let id = strings.len() as u32;
            strings.push(text.clone());
            map.insert(text, id);
            id
        };

    #[derive(Clone)]
    enum StrDef {
        Const(u32),
        Int(VReg),
        Bool(VReg),
        Concat(VReg, VReg),
    }

    for func in &mut program.functions {
        let mut any_changed = false;
        for _ in 0..16 {
            let mut def_counts: HashMap<VReg, usize> = HashMap::new();
            let mut copy_of: HashMap<VReg, VReg> = HashMap::new();
            let mut defs: HashMap<VReg, StrDef> = HashMap::new();
            for &p in &func.param_vregs {
                *def_counts.entry(p).or_insert(0) += 1;
            }
            for blk in &func.blocks {
                for inst in &blk.insts {
                    if let Some(d) = inst.dst() {
                        *def_counts.entry(d).or_insert(0) += 1;
                    }
                    match *inst {
                        IrInst::Copy { dst, src } => {
                            copy_of.insert(dst, src);
                        }
                        IrInst::ConstStr { dst, str_id } => {
                            defs.insert(dst, StrDef::Const(str_id));
                        }
                        IrInst::IntToStr { dst, val } => {
                            defs.insert(dst, StrDef::Int(val));
                        }
                        IrInst::BoolToStr { dst, val } => {
                            defs.insert(dst, StrDef::Bool(val));
                        }
                        IrInst::StrConcat { dst, lhs, rhs } => {
                            defs.insert(dst, StrDef::Concat(lhs, rhs));
                        }
                        _ => {}
                    }
                }
            }
            let resolve = |mut v: VReg| -> VReg {
                for _ in 0..16 {
                    if def_counts.get(&v) == Some(&1)
                        && let Some(&s) = copy_of.get(&v)
                    {
                        v = s;
                    } else {
                        break;
                    }
                }
                v
            };
            let single_def = |v: VReg| -> Option<&StrDef> {
                let r = resolve(v);
                (def_counts.get(&r) == Some(&1))
                    .then(|| defs.get(&r))
                    .flatten()
            };

            let mut round_changed = false;
            for bi in 0..func.blocks.len() {
                let old = std::mem::take(&mut func.blocks[bi].insts);
                let mut new_insts = Vec::with_capacity(old.len());
                for inst in old {
                    let IrInst::BinOp { dst, op, lhs, rhs } = inst else {
                        new_insts.push(inst);
                        continue;
                    };
                    if !matches!(op, IrBinOp::Eq | IrBinOp::Neq)
                        || func.vreg_types.get(lhs.0 as usize) != Some(&IrType::Str)
                        || func.vreg_types.get(rhs.0 as usize) != Some(&IrType::Str)
                    {
                        new_insts.push(inst);
                        continue;
                    }
                    let is_neq = op == IrBinOp::Neq;
                    let ld = single_def(lhs).cloned();
                    let rd = single_def(rhs).cloned();

                    let mut replaced = false;
                    match (ld, rd) {
                        (Some(StrDef::Const(a)), Some(StrDef::Const(b))) => {
                            let eq = program.strings[a as usize] == program.strings[b as usize];
                            new_insts.push(IrInst::ConstBool {
                                dst,
                                value: eq ^ is_neq,
                            });
                            replaced = true;
                        }
                        (Some(StrDef::Int(a)), Some(StrDef::Int(b)))
                        | (Some(StrDef::Bool(a)), Some(StrDef::Bool(b))) => {
                            new_insts.push(IrInst::BinOp {
                                dst,
                                op,
                                lhs: a,
                                rhs: b,
                            });
                            replaced = true;
                        }
                        (Some(StrDef::Int(v)), Some(StrDef::Const(tid)))
                        | (Some(StrDef::Const(tid)), Some(StrDef::Int(v))) => {
                            let target = &program.strings[tid as usize];
                            if let Ok(n) = target.parse::<i64>()
                                && n.to_string() == *target
                            {
                                let c = fresh_vreg(func, IrType::Int);
                                new_insts.push(IrInst::ConstInt { dst: c, value: n });
                                new_insts.push(IrInst::BinOp {
                                    dst,
                                    op,
                                    lhs: v,
                                    rhs: c,
                                });
                            } else {
                                new_insts.push(IrInst::ConstBool {
                                    dst,
                                    value: is_neq,
                                });
                            }
                            replaced = true;
                        }
                        (Some(StrDef::Bool(b)), Some(StrDef::Const(tid)))
                        | (Some(StrDef::Const(tid)), Some(StrDef::Bool(b))) => {
                            let target = program.strings[tid as usize].as_str();
                            match target {
                                "true" => {
                                    if is_neq {
                                        new_insts.push(IrInst::UnaryOp {
                                            dst,
                                            op: IrUnaryOp::Not,
                                            src: b,
                                        });
                                    } else {
                                        new_insts.push(IrInst::Copy { dst, src: b });
                                    }
                                }
                                "false" => {
                                    if is_neq {
                                        new_insts.push(IrInst::Copy { dst, src: b });
                                    } else {
                                        new_insts.push(IrInst::UnaryOp {
                                            dst,
                                            op: IrUnaryOp::Not,
                                            src: b,
                                        });
                                    }
                                }
                                _ => {
                                    new_insts.push(IrInst::ConstBool {
                                        dst,
                                        value: is_neq,
                                    });
                                }
                            }
                            replaced = true;
                        }
                        (Some(StrDef::Concat(cl, cr)), Some(StrDef::Const(tid)))
                        | (Some(StrDef::Const(tid)), Some(StrDef::Concat(cl, cr))) => {
                            if let Some(StrDef::Const(pid)) = single_def(cl) {
                                let prefix = program.strings[*pid as usize].clone();
                                let target = program.strings[tid as usize].clone();
                                if let Some(rest) = target.strip_prefix(&prefix) {
                                    let rid = intern_str(
                                        rest.to_string(),
                                        &mut program.strings,
                                        &mut intern,
                                    );
                                    let rv = fresh_vreg(func, IrType::Str);
                                    new_insts.push(IrInst::ConstStr {
                                        dst: rv,
                                        str_id: rid,
                                    });
                                    new_insts.push(IrInst::BinOp {
                                        dst,
                                        op,
                                        lhs: cr,
                                        rhs: rv,
                                    });
                                } else {
                                    new_insts.push(IrInst::ConstBool {
                                        dst,
                                        value: is_neq,
                                    });
                                }
                                replaced = true;
                            } else if let Some(StrDef::Const(sid)) = single_def(cr) {
                                let suffix = program.strings[*sid as usize].clone();
                                let target = program.strings[tid as usize].clone();
                                if let Some(rest) = target.strip_suffix(&suffix) {
                                    let rid = intern_str(
                                        rest.to_string(),
                                        &mut program.strings,
                                        &mut intern,
                                    );
                                    let rv = fresh_vreg(func, IrType::Str);
                                    new_insts.push(IrInst::ConstStr {
                                        dst: rv,
                                        str_id: rid,
                                    });
                                    new_insts.push(IrInst::BinOp {
                                        dst,
                                        op,
                                        lhs: cl,
                                        rhs: rv,
                                    });
                                } else {
                                    new_insts.push(IrInst::ConstBool {
                                        dst,
                                        value: is_neq,
                                    });
                                }
                                replaced = true;
                            }
                        }
                        (Some(StrDef::Concat(al, ar)), Some(StrDef::Concat(bl, br))) => {
                            if let (Some(StrDef::Const(pa)), Some(StrDef::Const(pb))) =
                                (single_def(al), single_def(bl))
                                && program.strings[*pa as usize] == program.strings[*pb as usize]
                            {
                                new_insts.push(IrInst::BinOp {
                                    dst,
                                    op,
                                    lhs: ar,
                                    rhs: br,
                                });
                                replaced = true;
                            } else if let (Some(StrDef::Const(sa)), Some(StrDef::Const(sb))) =
                                (single_def(ar), single_def(br))
                                && program.strings[*sa as usize] == program.strings[*sb as usize]
                            {
                                new_insts.push(IrInst::BinOp {
                                    dst,
                                    op,
                                    lhs: al,
                                    rhs: bl,
                                });
                                replaced = true;
                            }
                        }
                        _ => {}
                    }
                    if replaced {
                        round_changed = true;
                        any_changed = true;
                        report.string_compares_fused += 1;
                    } else {
                        new_insts.push(inst);
                    }
                }
                func.blocks[bi].insts = new_insts;
            }
            if !round_changed {
                break;
            }
        }
        if any_changed {
            for block in &mut func.blocks {
                simplify(&func.name, &func.vreg_types, block, report);
            }
            remove_dead_code(func, report);
        }
    }
}

/// Proves loop-indexed list accesses (`ListGetOrDefault`, `AssertInBounds`) are strictly
/// within `0 <= idx < list.len` using counted induction variable bounds and dominating
/// list-population invariants (1D, multi-step/sieve, and 2D flattened matrix indexing).
/// Rewrites proven `ListGetOrDefault` to unchecked `ListGet` and removes proven `AssertInBounds`.
fn eliminate_list_bounds_checks(func: &mut IrFunction, report: &mut OptimizationReport) {
    let n = func.blocks.len();
    if n < 2 {
        return;
    }
    let indices = block_indices(func);
    let Some(&entry_idx) = indices.get(&BlockId(0)) else {
        return;
    };
    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_pos: HashMap<VReg, Option<(usize, usize)>> = HashMap::new();
    let mut def_inst: HashMap<VReg, (usize, IrInst)> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
    let mut slot_store_counts: HashMap<SlotId, usize> = HashMap::new();
    let mut slot_loads: HashMap<SlotId, Vec<(usize, usize)>> = HashMap::new();
    let mut alloc_init_lens: HashMap<VReg, i64> = HashMap::new();

    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_pos.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (i_idx, inst) in block.insts.iter().enumerate() {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_pos.insert(dst, Some((b_idx, i_idx)));
                def_inst.insert(dst, (b_idx, inst.clone()));
            }
            match inst {
                IrInst::ConstInt { dst, value } => {
                    const_ints.insert(*dst, *value);
                }
                IrInst::Copy { dst, src } => {
                    copy_src.insert(*dst, *src);
                }
                IrInst::ListNew { dst, elems } => {
                    alloc_init_lens.insert(*dst, elems.len() as i64);
                }
                IrInst::StoreSlot { slot, .. } => {
                    *slot_store_counts.entry(*slot).or_insert(0) += 1;
                }
                IrInst::LoadSlot { slot, .. } => {
                    slot_loads.entry(*slot).or_default().push((b_idx, i_idx));
                }
                _ => {}
            }
        }
    }

    const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
    copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
    def_inst.retain(|r, _| def_counts.get(r) == Some(&1));

    let resolve_copy = |mut r: VReg| -> VReg {
        for _ in 0..32 {
            if let Some(&src) = copy_src.get(&r)
                && src != r
            {
                r = src;
            } else {
                break;
            }
        }
        r
    };
    let get_const_int = |r: VReg| -> Option<i64> { const_ints.get(&resolve_copy(r)).copied() };
    let dominates_pos = |pos: Option<(usize, usize)>, use_b: usize, use_i: usize| -> bool {
        match pos {
            None => true,
            Some((db, di)) => {
                if db == use_b {
                    di < use_i
                } else {
                    dom[use_b][db]
                }
            }
        }
    };
    let dominates_block = |r: VReg, use_b: usize| -> bool {
        let rr = resolve_copy(r);
        def_counts.get(&rr) == Some(&1)
            && match def_pos.get(&rr) {
                Some(None) => true,
                Some(Some((db, _))) => dom[use_b][*db],
                None => false,
            }
    };

    // Single-origin list tracking (ListNew or Ptr param, propagated via Copy & single-store dominating slots).
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    enum ListOrigin {
        Alloc(VReg),
        Param(VReg),
    }

    let mut list_vreg_origin: HashMap<VReg, ListOrigin> = HashMap::new();
    let mut list_slot_origin: HashMap<SlotId, ListOrigin> = HashMap::new();
    for (&dst, _) in &alloc_init_lens {
        if def_counts.get(&dst) == Some(&1) {
            list_vreg_origin.insert(dst, ListOrigin::Alloc(dst));
        }
    }
    for &p in &func.param_vregs {
        if func.vreg_types.get(p.0 as usize) == Some(&IrType::Ptr) {
            list_vreg_origin.insert(p, ListOrigin::Param(p));
        }
    }
    loop {
        let mut changed = false;
        for (b_idx, block) in func.blocks.iter().enumerate() {
            for (i_idx, inst) in block.insts.iter().enumerate() {
                match *inst {
                    IrInst::Copy { dst, src } => {
                        if def_counts.get(&dst) == Some(&1)
                            && let Some(&orig) = list_vreg_origin.get(&src)
                            && list_vreg_origin.insert(dst, orig) != Some(orig)
                        {
                            changed = true;
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        if let Some(&orig) = list_vreg_origin.get(&val) {
                            let single_dom_store = slot_store_counts.get(&slot) == Some(&1)
                                && slot_loads.get(&slot).is_none_or(|loads| {
                                    loads
                                        .iter()
                                        .all(|&(lb, li)| dominates_pos(Some((b_idx, i_idx)), lb, li))
                                });
                            if single_dom_store && list_slot_origin.insert(slot, orig) != Some(orig)
                            {
                                changed = true;
                            }
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if def_counts.get(&dst) == Some(&1)
                            && let Some(&orig) = list_slot_origin.get(&slot)
                            && list_vreg_origin.insert(dst, orig) != Some(orig)
                        {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Collect natural loops, sorted outermost first (largest body first).
    let mut loop_tails: HashMap<usize, Vec<usize>> = HashMap::new();
    for (tail, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&header) = indices.get(&succ)
                && dom[tail][header]
            {
                loop_tails.entry(header).or_default().push(tail);
            }
        }
    }
    if loop_tails.is_empty() {
        return;
    }

    struct NatLoop {
        header: usize,
        tails: Vec<usize>,
        body: HashSet<usize>,
        preheader: usize,
        then_idx: usize,
        exit_idx: usize,
    }

    let mut nat_loops: Vec<NatLoop> = Vec::new();
    for (header, tails) in loop_tails {
        if func.blocks[header].id == BlockId(0) {
            continue;
        }
        let mut body = HashSet::from([header]);
        let mut stack = tails.clone();
        while let Some(u) = stack.pop() {
            if body.insert(u) {
                for &p in &preds[u] {
                    if !body.contains(&p) {
                        stack.push(p);
                    }
                }
            }
        }
        let outside_preds: Vec<usize> = preds[header]
            .iter()
            .copied()
            .filter(|p| !body.contains(p))
            .collect();
        if outside_preds.len() != 1 {
            continue;
        }
        let preheader = outside_preds[0];
        if !dom[preheader][entry_idx] || !dom[header][preheader] {
            continue;
        }
        let IrTerminator::Branch {
            then_bb, else_bb, ..
        } = func.blocks[header].term
        else {
            continue;
        };
        let (Some(&then_idx), Some(&exit_idx)) = (indices.get(&then_bb), indices.get(&else_bb))
        else {
            continue;
        };
        if !body.contains(&then_idx) || body.contains(&exit_idx) {
            continue;
        }
        nat_loops.push(NatLoop {
            header,
            tails,
            body,
            preheader,
            then_idx,
            exit_idx,
        });
    }
    // Sort outermost first (larger body first; break ties by header index).
    nat_loops.sort_by(|a, b| {
        b.body
            .len()
            .cmp(&a.body.len())
            .then_with(|| a.header.cmp(&b.header))
    });

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum BoundExpr {
        Const(i64),
        ListLen(ListOrigin),
        VReg(VReg),
    }

    #[derive(Clone, Debug)]
    struct LoopIvFact {
        header: usize,
        then_idx: usize,
        body: HashSet<usize>,
        iv_slot: SlotId,
        init_min: i64,
        bound: BoundExpr,
        is_squared_bound: bool,
    }

    #[derive(Clone, Debug)]
    struct ListLenGuarantee {
        origin: ListOrigin,
        loop_header: usize,
        loop_body: HashSet<usize>,
        bound: BoundExpr,
    }

    // Track single-def VReg definitions of `ListLen(origin)` and `Mul(a, b)`.
    let vreg_list_len_origin = |r: VReg| -> Option<ListOrigin> {
        let rr = resolve_copy(r);
        if let Some((_, IrInst::ListLen { list, .. })) = def_inst.get(&rr) {
            list_vreg_origin.get(&resolve_copy(*list)).copied()
        } else {
            None
        }
    };

    // Helper: find the most recent StoreSlot to `slot` in `preheader` (walking up unique linear preds).
    let find_init_store = |slot: SlotId, start_b: usize| -> Option<(usize, usize, VReg)> {
        let mut cur = start_b;
        let mut visited = HashSet::new();
        for _ in 0..8 {
            if !visited.insert(cur) {
                break;
            }
            for (i_idx, inst) in func.blocks[cur].insts.iter().enumerate().rev() {
                if let IrInst::StoreSlot { slot: s, val } = *inst
                    && s == slot
                {
                    return Some((cur, i_idx, val));
                }
            }
            if preds[cur].len() == 1 {
                let p = preds[cur][0];
                if dom[cur][p] {
                    cur = p;
                    continue;
                }
            }
            break;
        }
        None
    };

    const SAFE_UPPER: i64 = 1_000_000_000_000;
    const SAFE_SQRT_UPPER: i64 = 1_000_000_000;

    let mut iv_facts: Vec<LoopIvFact> = Vec::new();
    let mut len_guarantees: Vec<ListLenGuarantee> = Vec::new();

    for nl in &nat_loops {
        let header_blk = &func.blocks[nl.header];
        let IrTerminator::Branch { cond, .. } = header_blk.term else {
            continue;
        };
        // Collect local header definitions.
        let mut h_loads: HashMap<VReg, SlotId> = HashMap::new();
        let mut h_copies: HashMap<VReg, VReg> = HashMap::new();
        let mut h_muls: HashMap<VReg, (VReg, VReg)> = HashMap::new();
        let mut h_lens: HashMap<VReg, VReg> = HashMap::new();
        let mut cond_cmp: Option<(IrBinOp, VReg, VReg)> = None;
        for inst in &header_blk.insts {
            match *inst {
                IrInst::LoadSlot { dst, slot } => {
                    h_loads.insert(dst, slot);
                }
                IrInst::Copy { dst, src } => {
                    h_copies.insert(dst, src);
                }
                IrInst::BinOp {
                    dst,
                    op: IrBinOp::Mul,
                    lhs,
                    rhs,
                } if !is_float_inst(&func.vreg_types, inst) => {
                    h_muls.insert(dst, (lhs, rhs));
                }
                IrInst::ListLen { dst, list } => {
                    h_lens.insert(dst, list);
                }
                IrInst::BinOp { dst, op, lhs, rhs }
                    if dst == cond
                        && matches!(op, IrBinOp::Lt | IrBinOp::Lte)
                        && !is_float_inst(&func.vreg_types, inst) =>
                {
                    cond_cmp = Some((op, lhs, rhs));
                }
                _ => {}
            }
        }
        let Some((cmp_op, lhs_raw, rhs_raw)) = cond_cmp else {
            continue;
        };
        let resolve_h = |mut r: VReg| -> VReg {
            for _ in 0..16 {
                if let Some(&s) = h_copies.get(&r) {
                    r = s;
                } else if let Some(&s) = copy_src.get(&r) {
                    r = s;
                } else {
                    break;
                }
            }
            r
        };
        let lhs_r = resolve_h(lhs_raw);
        let rhs_r = resolve_h(rhs_raw);

        // Identify induction variable slot: either `iv < bound` or `iv * iv < bound`.
        let (iv_slot, is_squared_bound) = if let Some(&s) = h_loads.get(&lhs_r) {
            (s, false)
        } else if let Some(&(ma, mb)) = h_muls.get(&lhs_r) {
            let ma_r = resolve_h(ma);
            let mb_r = resolve_h(mb);
            match (h_loads.get(&ma_r), h_loads.get(&mb_r)) {
                (Some(&sa), Some(&sb)) if sa == sb => (sa, true),
                _ => continue,
            }
        } else {
            continue;
        };
        if func.slots.get(iv_slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
            continue;
        }

        // Resolve bound expression (must be loop-invariant).
        let bound_expr = if let Some(c) = get_const_int(rhs_r) {
            let adj = if cmp_op == IrBinOp::Lte {
                match c.checked_add(1) {
                    Some(v) => v,
                    None => continue,
                }
            } else {
                c
            };
            if !(0..=SAFE_UPPER).contains(&adj) {
                continue;
            }
            BoundExpr::Const(adj)
        } else if cmp_op == IrBinOp::Lt {
            if let Some(&lreg) = h_lens.get(&rhs_r) {
                let lr = resolve_h(lreg);
                let orig = list_vreg_origin
                    .get(&lr)
                    .copied()
                    .or_else(|| h_loads.get(&lr).and_then(|s| list_slot_origin.get(s).copied()));
                let Some(orig) = orig else {
                    continue;
                };
                BoundExpr::ListLen(orig)
            } else if let Some(orig) = vreg_list_len_origin(rhs_r)
                && dominates_block(rhs_r, nl.preheader)
            {
                BoundExpr::ListLen(orig)
            } else if dominates_block(rhs_r, nl.preheader)
                && func.vreg_types.get(rhs_r.0 as usize) == Some(&IrType::Int)
            {
                BoundExpr::VReg(rhs_r)
            } else {
                continue;
            }
        } else {
            continue;
        };

        // Check every store to `iv_slot` inside `nl.body`: must be a single `iv = iv + step`.
        let mut iv_stores: Vec<(usize, usize, VReg)> = Vec::new();
        for &bi in &nl.body {
            for (ii, inst) in func.blocks[bi].insts.iter().enumerate() {
                if let IrInst::StoreSlot { slot, val } = *inst
                    && slot == iv_slot
                {
                    iv_stores.push((bi, ii, val));
                }
            }
        }
        if iv_stores.len() != 1 {
            continue;
        }
        let (store_b, store_i, store_val) = iv_stores[0];
        // Inspect the block `store_b` up to `store_i` to confirm `store_val == LoadSlot(iv_slot) + step`.
        let mut b_loads: HashMap<VReg, SlotId> = HashMap::new();
        let mut b_copies: HashMap<VReg, VReg> = HashMap::new();
        let mut step_vreg: Option<VReg> = None;
        for (ii, inst) in func.blocks[store_b].insts[..store_i].iter().enumerate() {
            let _ = ii;
            match *inst {
                IrInst::LoadSlot { dst, slot } => {
                    b_loads.insert(dst, slot);
                }
                IrInst::Copy { dst, src } => {
                    b_copies.insert(dst, src);
                }
                IrInst::BinOp {
                    dst,
                    op: IrBinOp::Add,
                    lhs,
                    rhs,
                } if !is_float_inst(&func.vreg_types, inst) => {
                    let target = b_copies.get(&store_val).copied().unwrap_or(store_val);
                    if dst == store_val || dst == target {
                        let lr = b_copies.get(&lhs).copied().unwrap_or(lhs);
                        let rr = b_copies.get(&rhs).copied().unwrap_or(rhs);
                        let lhs_is_iv = b_loads.get(&lr) == Some(&iv_slot)
                            || (store_b == nl.header && h_loads.get(&lr) == Some(&iv_slot))
                            || matches!(def_inst.get(&lr), Some(&(db, IrInst::LoadSlot { slot, .. })) if slot == iv_slot && dom[store_b][db] && nl.body.contains(&db));
                        let rhs_is_iv = b_loads.get(&rr) == Some(&iv_slot)
                            || (store_b == nl.header && h_loads.get(&rr) == Some(&iv_slot))
                            || matches!(def_inst.get(&rr), Some(&(db, IrInst::LoadSlot { slot, .. })) if slot == iv_slot && dom[store_b][db] && nl.body.contains(&db));
                        if lhs_is_iv && !rhs_is_iv {
                            step_vreg = Some(rr);
                        } else if rhs_is_iv && !lhs_is_iv {
                            step_vreg = Some(lr);
                        }
                    }
                }
                _ => {}
            }
        }
        let Some(step_r) = step_vreg else {
            continue;
        };

        // Active outer IV facts enclosing `nl.header`.
        let outer_iv_for_slot = |slot: SlotId| -> Option<&LoopIvFact> {
            iv_facts
                .iter()
                .rev()
                .find(|f| f.iv_slot == slot && f.body.contains(&nl.header))
        };

        // Verify `step >= 1` and wrap-free.
        let mut step_is_const_one = false;
        let step_ok = if let Some(sc) = get_const_int(step_r) {
            if sc == 1 {
                step_is_const_one = true;
            }
            (1..=SAFE_SQRT_UPPER).contains(&sc)
        } else {
            // Allow `step` to be an enclosing outer IV proven `>= 1` with safe upper bound.
            let step_slot = b_loads.get(&step_r).copied().or_else(|| {
                if let Some(&(db, IrInst::LoadSlot { slot, .. })) = def_inst.get(&resolve_copy(step_r))
                    && dom[store_b][db]
                {
                    Some(slot)
                } else {
                    None
                }
            });
            if let Some(ss) = step_slot
                && let Some(outer) = outer_iv_for_slot(ss)
                && outer.init_min >= 1
            {
                let outer_safe = match outer.bound {
                    BoundExpr::Const(c) => c <= SAFE_SQRT_UPPER,
                    BoundExpr::ListLen(_) | BoundExpr::VReg(_) => true,
                };
                let inner_safe = match bound_expr {
                    BoundExpr::Const(c) => c <= SAFE_SQRT_UPPER,
                    BoundExpr::ListLen(_) => true,
                    BoundExpr::VReg(v) => match outer.bound {
                        BoundExpr::VReg(ov) => v == ov,
                        BoundExpr::ListLen(_) => true,
                        BoundExpr::Const(c) => c <= SAFE_SQRT_UPPER,
                    },
                };
                outer_safe && inner_safe
            } else {
                false
            }
        };
        if !step_ok {
            continue;
        }

        // Verify `iv_slot` initial value is proven `>= 0` (and `>= 1` if `is_squared_bound`).
        let Some((init_b, init_i, init_val)) = find_init_store(iv_slot, nl.preheader) else {
            continue;
        };
        let eval_nonneg_init = |val: VReg| -> Option<i64> {
            let rv = resolve_copy(val);
            if let Some(c) = get_const_int(rv) {
                return (c >= 0).then_some(c);
            }
            // Look up local defs in `init_b` up to `init_i`.
            let mut local_loads: HashMap<VReg, SlotId> = HashMap::new();
            let mut local_bins: HashMap<VReg, (IrBinOp, VReg, VReg)> = HashMap::new();
            for inst in &func.blocks[init_b].insts[..init_i] {
                match *inst {
                    IrInst::LoadSlot { dst, slot } => {
                        local_loads.insert(dst, slot);
                    }
                    IrInst::BinOp { dst, op, lhs, rhs }
                        if !is_float_inst(&func.vreg_types, inst) =>
                    {
                        local_bins.insert(dst, (op, lhs, rhs));
                    }
                    _ => {}
                }
            }
            let operand_nonneg = |r: VReg| -> Option<(i64, bool)> {
                let rr = resolve_copy(r);
                if let Some(c) = get_const_int(rr) {
                    return (0..=SAFE_SQRT_UPPER).contains(&c).then_some((c, true));
                }
                let s = local_loads.get(&rr).copied().or_else(|| {
                    if let Some(&(db, IrInst::LoadSlot { slot, .. })) = def_inst.get(&rr)
                        && dom[init_b][db]
                    {
                        Some(slot)
                    } else {
                        None
                    }
                })?;
                let outer = outer_iv_for_slot(s)?;
                if outer.init_min < 0 {
                    return None;
                }
                let small = outer.is_squared_bound
                    || matches!(outer.bound, BoundExpr::Const(c) if c <= SAFE_SQRT_UPPER);
                Some((outer.init_min, small))
            };
            if let Some((m, _)) = operand_nonneg(rv) {
                return Some(m);
            }
            if let Some(&(op, a, b)) = local_bins.get(&rv) {
                let (ma, sa) = operand_nonneg(a)?;
                let (mb, sb) = operand_nonneg(b)?;
                match op {
                    IrBinOp::Mul if sa && sb => ma.checked_mul(mb),
                    IrBinOp::Add if sa && sb => ma.checked_add(mb),
                    _ => None,
                }
            } else {
                None
            }
        };

        let Some(init_min) = eval_nonneg_init(init_val) else {
            continue;
        };
        if is_squared_bound && init_min < 1 {
            continue;
        }

        // Check if this loop is an unconditional `0..bound` append loop providing `ListLenGuarantee`.
        if !is_squared_bound && init_min == 0 && get_const_int(init_val) == Some(0) && step_is_const_one
        {
            // Ensure NO block in `nl.body` exits the loop except `nl.header -> nl.exit_idx`.
            let single_exit = nl.body.iter().all(|&bi| {
                for succ in successors(&func.blocks[bi].term) {
                    let Some(&si) = indices.get(&succ) else {
                        return false;
                    };
                    if !nl.body.contains(&si) && !(bi == nl.header && si == nl.exit_idx) {
                        return false;
                    }
                }
                true
            });
            // Ensure `store_b` dominates all backedge tails and is not inside a sub-loop.
            let step_every_iter = nl.tails.iter().all(|&t| dom[t][store_b]);
            if single_exit && step_every_iter {
                for &bi in &nl.body {
                    // `ListAppend` in `bi` executes every iteration if `bi` dominates all tails
                    // and `bi` is dominated by `then_idx`.
                    if !dom[bi][nl.then_idx] || !nl.tails.iter().all(|&t| dom[t][bi]) {
                        continue;
                    }
                    for inst in &func.blocks[bi].insts {
                        if let IrInst::ListAppend { list, .. } = *inst
                            && let Some(&orig) = list_vreg_origin.get(&resolve_copy(list))
                        {
                            len_guarantees.push(ListLenGuarantee {
                                origin: orig,
                                loop_header: nl.header,
                                loop_body: nl.body.clone(),
                                bound: bound_expr,
                            });
                        }
                    }
                }
            }
        }

        iv_facts.push(LoopIvFact {
            header: nl.header,
            then_idx: nl.then_idx,
            body: nl.body.clone(),
            iv_slot,
            init_min,
            bound: bound_expr,
            is_squared_bound,
        });
    }

    if iv_facts.is_empty() {
        return;
    }

    // Helper: check if `orig` is guaranteed to have length `>= need` at block `use_b`.
    let orig_has_len_at = |orig: ListOrigin, need: BoundExpr, use_b: usize| -> bool {
        if need == BoundExpr::ListLen(orig) {
            return true;
        }
        if let BoundExpr::Const(req_c) = need {
            if let ListOrigin::Alloc(a_vreg) = orig
                && alloc_init_lens.get(&a_vreg).copied().unwrap_or(0) >= req_c
            {
                return true;
            }
            for g in &len_guarantees {
                if g.origin == orig
                    && dom[use_b][g.loop_header]
                    && !g.loop_body.contains(&use_b)
                    && matches!(g.bound, BoundExpr::Const(gc) if gc >= req_c)
                {
                    return true;
                }
            }
        }
        if let BoundExpr::VReg(req_v) = need {
            let rv = resolve_copy(req_v);
            for g in &len_guarantees {
                if g.origin == orig
                    && dom[use_b][g.loop_header]
                    && !g.loop_body.contains(&use_b)
                    && matches!(g.bound, BoundExpr::VReg(gv) if resolve_copy(gv) == rv)
                {
                    return true;
                }
            }
        }
        false
    };

    // Helper: check if `orig` has length >= `b1 * b2` at `use_b`.
    let orig_has_prod_len_at =
        |orig: ListOrigin, b1: BoundExpr, b2: BoundExpr, use_b: usize| -> bool {
            match (b1, b2) {
                (BoundExpr::Const(c1), BoundExpr::Const(c2)) => {
                    if let Some(prod) = c1.checked_mul(c2) {
                        orig_has_len_at(orig, BoundExpr::Const(prod), use_b)
                    } else {
                        false
                    }
                }
                (BoundExpr::VReg(v1), BoundExpr::VReg(v2)) => {
                    let r1 = resolve_copy(v1);
                    let r2 = resolve_copy(v2);
                    for g in &len_guarantees {
                        if g.origin == orig
                            && dom[use_b][g.loop_header]
                            && !g.loop_body.contains(&use_b)
                            && let BoundExpr::VReg(gv) = g.bound
                            && let Some((_, IrInst::BinOp { op: IrBinOp::Mul, lhs, rhs, .. })) =
                                def_inst.get(&resolve_copy(gv))
                        {
                            let la = resolve_copy(*lhs);
                            let rb = resolve_copy(*rhs);
                            if (la == r1 && rb == r2) || (la == r2 && rb == r1) {
                                return true;
                            }
                        }
                    }
                    false
                }
                _ => false,
            }
        };

    // Pass over every block inside at least one proved loop: derive local index bounds & rewrite!
    #[derive(Clone, Copy, Debug)]
    enum IdxFact {
        Range1D(BoundExpr),          // 0 <= v < bound
        RowStride(BoundExpr, BoundExpr), // v = row * stride, 0 <= row < row_bound
        Range2D(BoundExpr, BoundExpr),   // 0 <= v < row_bound * col_bound
    }

    // Track `LoadSlot` and `Mul` facts from dominating blocks (e.g., LICM-hoisted `row * cols` or
    // `ForEachList` header `cur_i = LoadSlot(__idx)` used directly in `body_bb`).
    let mut blk_vreg_facts: Vec<HashMap<VReg, IdxFact>> = vec![HashMap::new(); n];
    // Process blocks in topological/dominator order by looping a couple times (handles any block numbering).
    // First seed facts in each block where active IVs apply.
    for _ in 0..2 {
        for bi in 0..n {
            let active_ivs: Vec<&LoopIvFact> = iv_facts
                .iter()
                .filter(|f| f.body.contains(&bi))
                .collect();
            if active_ivs.is_empty() {
                continue;
            }
            // Start with facts from immediate dominators whose IVs are STILL active in `bi`.
            let mut local_facts: HashMap<VReg, IdxFact> = HashMap::new();
            for other in 0..n {
                if other != bi && dom[bi][other] {
                    // Only inherit facts from `other` if every IV active in `other` is still active in `bi`
                    // (or specifically only inherit facts for VRegs defined in `other` where the underlying
                    // loop still encloses `bi`).
                    for (&vr, &fact) in &blk_vreg_facts[other] {
                        let valid_here = match fact {
                            IdxFact::Range1D(b) => active_ivs.iter().any(|f| f.bound == b),
                            IdxFact::RowStride(rb, _) => active_ivs.iter().any(|f| f.bound == rb),
                            IdxFact::Range2D(rb, cb) => {
                                active_ivs.iter().any(|f| f.bound == rb)
                                    && active_ivs.iter().any(|f| f.bound == cb)
                            }
                        };
                        if valid_here {
                            local_facts.insert(vr, fact);
                        }
                    }
                }
            }

            let iv_for_slot = |slot: SlotId| -> Option<&LoopIvFact> {
                // Only valid if `bi` is dominated by the loop header's `then_idx` (NOT the header itself
                // before the guard branch!). Wait: `ForEachList` loads `cur_i` in the header and uses it
                // in `body_bb`! So we record the fact on `LoadSlot` in the header too, and only ACT on
                // facts inside blocks dominated by `then_idx`!
                active_ivs.iter().rev().find(|f| f.iv_slot == slot).copied()
            };

            let as_bound_expr = |r: VReg| -> Option<BoundExpr> {
                let rr = resolve_copy(r);
                if let Some(c) = get_const_int(rr) {
                    (c > 0 && c <= SAFE_SQRT_UPPER).then_some(BoundExpr::Const(c))
                } else if let Some(orig) = vreg_list_len_origin(rr) {
                    Some(BoundExpr::ListLen(orig))
                } else if dominates_block(rr, bi)
                    && func.vreg_types.get(rr.0 as usize) == Some(&IrType::Int)
                {
                    Some(BoundExpr::VReg(rr))
                } else {
                    None
                }
            };

            let mut slot_written_here: HashSet<SlotId> = HashSet::new();
            for inst in &func.blocks[bi].insts {
                match *inst {
                    IrInst::StoreSlot { slot, .. } => {
                        slot_written_here.insert(slot);
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if !slot_written_here.contains(&slot)
                            && let Some(iv) = iv_for_slot(slot)
                            && iv.init_min >= 0
                        {
                            local_facts.insert(dst, IdxFact::Range1D(iv.bound));
                        }
                    }
                    IrInst::Copy { dst, src } => {
                        if let Some(&f) = local_facts.get(&src) {
                            local_facts.insert(dst, f);
                        }
                    }
                    IrInst::BinOp {
                        dst,
                        op: IrBinOp::Mul,
                        lhs,
                        rhs,
                    } if !is_float_inst(&func.vreg_types, inst) => {
                        if let Some(IdxFact::Range1D(rb)) = local_facts.get(&lhs).copied()
                            && let Some(stride) = as_bound_expr(rhs)
                        {
                            local_facts.insert(dst, IdxFact::RowStride(rb, stride));
                        } else if let Some(IdxFact::Range1D(rb)) = local_facts.get(&rhs).copied()
                            && let Some(stride) = as_bound_expr(lhs)
                        {
                            local_facts.insert(dst, IdxFact::RowStride(rb, stride));
                        }
                    }
                    IrInst::BinOp {
                        dst,
                        op: IrBinOp::Add,
                        lhs,
                        rhs,
                    } if !is_float_inst(&func.vreg_types, inst) => {
                        match (local_facts.get(&lhs).copied(), local_facts.get(&rhs).copied()) {
                            (
                                Some(IdxFact::RowStride(rb, stride)),
                                Some(IdxFact::Range1D(cb)),
                            )
                            | (
                                Some(IdxFact::Range1D(cb)),
                                Some(IdxFact::RowStride(rb, stride)),
                            ) if stride == cb => {
                                local_facts.insert(dst, IdxFact::Range2D(rb, cb));
                            }
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
            blk_vreg_facts[bi] = local_facts;
        }
    }

    // Now rewrite `ListGetOrDefault` and `AssertInBounds` in blocks strictly inside guarded loop bodies!
    // Check that `bi` is NOT the header of any loop whose bound is being relied upon!
    let header_set_for_bound = |bi: usize, b: BoundExpr| -> bool {
        iv_facts
            .iter()
            .any(|f| f.body.contains(&bi) && f.bound == b && bi != f.header && dom[bi][f.then_idx])
    };

    let func_name = func.name.clone();
    for bi in 0..n {
        if blk_vreg_facts[bi].is_empty() {
            continue;
        }
        let blk_id = func.blocks[bi].id;
        let facts = &blk_vreg_facts[bi];
        for inst in &mut func.blocks[bi].insts {
            match *inst {
                IrInst::ListGetOrDefault { dst, list, idx, .. } => {
                    let Some(&orig) = list_vreg_origin.get(&resolve_copy(list)) else {
                        continue;
                    };
                    let proved = match facts.get(&idx).copied() {
                        Some(IdxFact::Range1D(b)) => {
                            header_set_for_bound(bi, b) && orig_has_len_at(orig, b, bi)
                        }
                        Some(IdxFact::Range2D(rb, cb)) => {
                            header_set_for_bound(bi, rb)
                                && header_set_for_bound(bi, cb)
                                && orig_has_prod_len_at(orig, rb, cb, bi)
                        }
                        _ => false,
                    };
                    if proved {
                        *inst = IrInst::ListGet { dst, list, idx };
                        report.bounds_checks_elided += 1;
                    }
                }
                IrInst::AssertInBounds { list, idx, .. } => {
                    let Some(&orig) = list_vreg_origin.get(&resolve_copy(list)) else {
                        continue;
                    };
                    let proved = match facts.get(&idx).copied() {
                        Some(IdxFact::Range1D(b)) => {
                            header_set_for_bound(bi, b) && orig_has_len_at(orig, b, bi)
                        }
                        Some(IdxFact::Range2D(rb, cb)) => {
                            header_set_for_bound(bi, rb)
                                && header_set_for_bound(bi, cb)
                                && orig_has_prod_len_at(orig, rb, cb, bi)
                        }
                        _ => false,
                    };
                    if proved {
                        report.eliminate(&func_name, blk_id, inst);
                        report.bounds_checks_elided += 1;
                    }
                }
                _ => {}
            }
        }
    }
}

/// Automatically splits local, non-escaping `List<Record>` allocations (AoS) into `K`
/// parallel contiguous scalar lists (SoA) when every appended element is a fixed-arity
/// `AllocRecord` of scalar fields (`Int | Float | Bool`) and every read feeds only `LoadField`.
fn scalarize_record_lists_soa(func: &mut IrFunction, report: &mut OptimizationReport) {
    let n = func.blocks.len();
    if n == 0 {
        return;
    }
    let indices = block_indices(func);
    if !indices.contains_key(&BlockId(0)) {
        return;
    }
    let mut preds = vec![Vec::new(); n];
    for (i, block) in func.blocks.iter().enumerate() {
        for succ in successors(&block.term) {
            if let Some(&s_idx) = indices.get(&succ) {
                preds[s_idx].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_pos: HashMap<VReg, Option<(usize, usize)>> = HashMap::new();
    let mut slot_store_counts: HashMap<SlotId, usize> = HashMap::new();
    let mut slot_loads: HashMap<SlotId, Vec<(usize, usize)>> = HashMap::new();
    let mut slot_single_val: HashMap<SlotId, (usize, usize, VReg)> = HashMap::new();
    let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
    let mut records: HashMap<VReg, Vec<VReg>> = HashMap::new();
    let mut cand_lists: Vec<(VReg, Vec<VReg>)> = Vec::new();

    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_pos.insert(p, None);
    }
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for (i_idx, inst) in block.insts.iter().enumerate() {
            if let Some(dst) = inst.dst() {
                *def_counts.entry(dst).or_insert(0) += 1;
                def_pos.insert(dst, Some((b_idx, i_idx)));
            }
            match inst {
                IrInst::Copy { dst, src } => {
                    copy_src.insert(*dst, *src);
                }
                IrInst::AllocRecord { dst, fields } => {
                    records.insert(*dst, fields.clone());
                }
                IrInst::ListNew { dst, elems } => {
                    cand_lists.push((*dst, elems.clone()));
                }
                IrInst::StoreSlot { slot, val } => {
                    *slot_store_counts.entry(*slot).or_insert(0) += 1;
                    slot_single_val.insert(*slot, (b_idx, i_idx, *val));
                }
                IrInst::LoadSlot { slot, .. } => {
                    slot_loads.entry(*slot).or_default().push((b_idx, i_idx));
                }
                _ => {}
            }
        }
    }
    if cand_lists.is_empty() || records.is_empty() {
        return;
    }

    copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
    records.retain(|r, _| def_counts.get(r) == Some(&1));

    let dominates_pos = |pos: Option<(usize, usize)>, use_b: usize, use_i: usize| -> bool {
        match pos {
            None => true,
            Some((db, di)) => {
                if db == use_b {
                    di < use_i
                } else {
                    dom[use_b][db]
                }
            }
        }
    };
    let is_single_dom_slot = |slot: SlotId| -> Option<(usize, usize, VReg)> {
        if slot_store_counts.get(&slot) != Some(&1) {
            return None;
        }
        let &(sb, si, sv) = slot_single_val.get(&slot)?;
        let dom_all = slot_loads
            .get(&slot)
            .is_none_or(|ls| ls.iter().all(|&(lb, li)| dominates_pos(Some((sb, si)), lb, li)));
        dom_all.then_some((sb, si, sv))
    };

    // Resolve a VReg to its defining `AllocRecord` through Copy and single-store dominating slots.
    let resolve_record = |mut r: VReg| -> Option<(VReg, &Vec<VReg>)> {
        for _ in 0..16 {
            if let Some(fields) = records.get(&r) {
                return Some((r, fields));
            }
            if let Some(&s) = copy_src.get(&r) {
                r = s;
                continue;
            }
            // Check if defined by LoadSlot of a single-store dominating slot.
            if def_counts.get(&r) == Some(&1)
                && let Some(Some((db, di))) = def_pos.get(&r)
                && let IrInst::LoadSlot { slot, .. } = func.blocks[*db].insts[*di]
                && let Some((_, _, sv)) = is_single_dom_slot(slot)
            {
                r = sv;
                continue;
            }
            break;
        }
        None
    };

    struct SoaPlan {
        root: VReg,
        arity: usize,
        field_types: Vec<IrType>,
        list_vregs: HashSet<VReg>,
        list_slots: HashSet<SlotId>,
        // For each ListGet/ListGetOrDefault dst VReg: (set of field indices loaded, all elem aliases)
        elem_reads: HashMap<VReg, BTreeSet<usize>>,
        elem_alias_to_read: HashMap<VReg, VReg>,
        elem_slots: HashSet<SlotId>,
        // For each ListAppend at (b, i): field VRegs to append.
        append_fields: HashMap<(usize, usize), Vec<VReg>>,
        // For each ListGetOrDefault at (b, i): default field VRegs.
        default_fields: HashMap<(usize, usize), Vec<VReg>>,
        // Initial elems fields (for non-empty ListNew).
        init_elem_fields: Vec<Vec<VReg>>,
    }

    let mut plans: Vec<SoaPlan> = Vec::new();
    let mut claimed_slots: HashSet<SlotId> = HashSet::new();

    'cand: for (root, init_elems) in cand_lists {
        if def_counts.get(&root) != Some(&1) {
            continue;
        }
        let mut list_vregs: HashSet<VReg> = HashSet::from([root]);
        let mut list_slots: HashSet<SlotId> = HashSet::new();
        // Propagate list aliases through Copy and single-store dominating slots.
        loop {
            let mut changed = false;
            for block in &func.blocks {
                for inst in &block.insts {
                    match *inst {
                        IrInst::Copy { dst, src } => {
                            if list_vregs.contains(&src) {
                                if def_counts.get(&dst) != Some(&1) {
                                    continue 'cand;
                                }
                                if list_vregs.insert(dst) {
                                    changed = true;
                                }
                            }
                        }
                        IrInst::StoreSlot { slot, val } => {
                            if list_vregs.contains(&val) {
                                if is_single_dom_slot(slot).is_none() || claimed_slots.contains(&slot)
                                {
                                    continue 'cand;
                                }
                                if list_slots.insert(slot) {
                                    changed = true;
                                }
                            }
                        }
                        IrInst::LoadSlot { dst, slot } => {
                            if list_slots.contains(&slot) {
                                if def_counts.get(&dst) != Some(&1) {
                                    continue 'cand;
                                }
                                if list_vregs.insert(dst) {
                                    changed = true;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Check every use of `list_vregs` across all blocks & terminators.
        let mut arity: Option<usize> = None;
        let mut field_types: Vec<IrType> = Vec::new();
        let mut init_elem_fields: Vec<Vec<VReg>> = Vec::new();
        let mut append_fields: HashMap<(usize, usize), Vec<VReg>> = HashMap::new();
        let mut default_fields: HashMap<(usize, usize), Vec<VReg>> = HashMap::new();
        let mut elem_roots: HashSet<VReg> = HashSet::new();
        let mut append_count = 0usize;

        let check_fields = |fields: &[VReg],
                            arity: &mut Option<usize>,
                            field_types: &mut Vec<IrType>|
         -> bool {
            if fields.is_empty() || fields.len() > 8 {
                return false;
            }
            let tys: Vec<IrType> = fields
                .iter()
                .map(|f| {
                    func.vreg_types
                        .get(f.0 as usize)
                        .copied()
                        .unwrap_or(IrType::Void)
                })
                .collect();
            if !tys
                .iter()
                .all(|t| matches!(t, IrType::Int | IrType::Float | IrType::Bool))
            {
                return false;
            }
            match *arity {
                None => {
                    *arity = Some(fields.len());
                    *field_types = tys;
                    true
                }
                Some(k) => k == fields.len() && *field_types == tys,
            }
        };

        for &e in &init_elems {
            let Some((_, fields)) = resolve_record(e) else {
                continue 'cand;
            };
            if !check_fields(fields, &mut arity, &mut field_types) {
                continue 'cand;
            }
            let Some(Some((rb, ri))) = def_pos.get(&root) else {
                continue 'cand;
            };
            if !fields
                .iter()
                .all(|f| def_counts.get(f) == Some(&1) && dominates_pos(def_pos.get(f).copied().flatten(), *rb, *ri))
            {
                continue 'cand;
            }
            init_elem_fields.push(fields.clone());
        }

        for (bi, block) in func.blocks.iter().enumerate() {
            if let IrTerminator::Branch { cond, .. } | IrTerminator::Return(Some(cond)) = block.term
                && list_vregs.contains(&cond)
            {
                continue 'cand;
            }
            for (ii, inst) in block.insts.iter().enumerate() {
                let uses_list = inst_operands_readonly(inst)
                    .iter()
                    .any(|r| list_vregs.contains(r));
                if !uses_list {
                    continue;
                }
                match *inst {
                    IrInst::Copy { .. }
                    | IrInst::StoreSlot { .. }
                    | IrInst::ListLen { .. }
                    | IrInst::AssertInBounds { .. } => {}
                    IrInst::ListAppend { list, val } => {
                        if !list_vregs.contains(&list) || list_vregs.contains(&val) {
                            continue 'cand;
                        }
                        let Some((_, fields)) = resolve_record(val) else {
                            continue 'cand;
                        };
                        if !check_fields(fields, &mut arity, &mut field_types) {
                            continue 'cand;
                        }
                        if !fields.iter().all(|f| {
                            def_counts.get(f) == Some(&1)
                                && dominates_pos(def_pos.get(f).copied().flatten(), bi, ii)
                        }) {
                            continue 'cand;
                        }
                        append_fields.insert((bi, ii), fields.clone());
                        append_count += 1;
                    }
                    IrInst::ListGet { dst, list, idx } => {
                        if !list_vregs.contains(&list)
                            || list_vregs.contains(&idx)
                            || def_counts.get(&dst) != Some(&1)
                        {
                            continue 'cand;
                        }
                        elem_roots.insert(dst);
                    }
                    IrInst::ListGetOrDefault {
                        dst,
                        list,
                        idx,
                        default,
                    } => {
                        if !list_vregs.contains(&list)
                            || list_vregs.contains(&idx)
                            || list_vregs.contains(&default)
                            || def_counts.get(&dst) != Some(&1)
                        {
                            continue 'cand;
                        }
                        let Some((_, def_f)) = resolve_record(default) else {
                            continue 'cand;
                        };
                        if !check_fields(def_f, &mut arity, &mut field_types) {
                            continue 'cand;
                        }
                        if !def_f.iter().all(|f| {
                            def_counts.get(f) == Some(&1)
                                && dominates_pos(def_pos.get(f).copied().flatten(), bi, ii)
                        }) {
                            continue 'cand;
                        }
                        default_fields.insert((bi, ii), def_f.clone());
                        elem_roots.insert(dst);
                    }
                    _ => continue 'cand,
                }
            }
        }

        let Some(k) = arity else {
            continue;
        };
        if (append_count == 0 && init_elem_fields.is_empty()) || elem_roots.is_empty() {
            continue;
        }

        // Propagate element aliases and verify EVERY use of every loaded element is ONLY `LoadField`.
        let mut elem_alias_to_read: HashMap<VReg, VReg> =
            elem_roots.iter().map(|&r| (r, r)).collect();
        let mut elem_slot_to_read: HashMap<SlotId, VReg> = HashMap::new();
        loop {
            let mut changed = false;
            for block in &func.blocks {
                for inst in &block.insts {
                    match *inst {
                        IrInst::Copy { dst, src } => {
                            if let Some(&eroot) = elem_alias_to_read.get(&src) {
                                if def_counts.get(&dst) != Some(&1) {
                                    continue 'cand;
                                }
                                if elem_alias_to_read.insert(dst, eroot) != Some(eroot) {
                                    changed = true;
                                }
                            }
                        }
                        IrInst::StoreSlot { slot, val } => {
                            if let Some(&eroot) = elem_alias_to_read.get(&val) {
                                if is_single_dom_slot(slot).is_none()
                                    || list_slots.contains(&slot)
                                    || claimed_slots.contains(&slot)
                                {
                                    continue 'cand;
                                }
                                if elem_slot_to_read.insert(slot, eroot) != Some(eroot) {
                                    changed = true;
                                }
                            }
                        }
                        IrInst::LoadSlot { dst, slot } => {
                            if let Some(&eroot) = elem_slot_to_read.get(&slot) {
                                if def_counts.get(&dst) != Some(&1) {
                                    continue 'cand;
                                }
                                if elem_alias_to_read.insert(dst, eroot) != Some(eroot) {
                                    changed = true;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let mut elem_reads: HashMap<VReg, BTreeSet<usize>> = elem_roots
            .iter()
            .map(|&r| (r, BTreeSet::new()))
            .collect();

        for block in &func.blocks {
            if let IrTerminator::Branch { cond, .. } | IrTerminator::Return(Some(cond)) = block.term
                && elem_alias_to_read.contains_key(&cond)
            {
                continue 'cand;
            }
            for inst in &block.insts {
                let uses_elem = inst_operands_readonly(inst)
                    .iter()
                    .any(|r| elem_alias_to_read.contains_key(r));
                if !uses_elem {
                    continue;
                }
                match *inst {
                    IrInst::Copy { .. } | IrInst::StoreSlot { .. } => {}
                    IrInst::LoadField { ptr, field_idx, .. } => {
                        let Some(&eroot) = elem_alias_to_read.get(&ptr) else {
                            continue 'cand;
                        };
                        if (field_idx as usize) >= k {
                            continue 'cand;
                        }
                        elem_reads
                            .entry(eroot)
                            .or_default()
                            .insert(field_idx as usize);
                    }
                    _ => continue 'cand,
                }
            }
        }

        for &s in &list_slots {
            claimed_slots.insert(s);
        }
        let elem_slots: HashSet<SlotId> = elem_slot_to_read.keys().copied().collect();
        for &s in &elem_slots {
            claimed_slots.insert(s);
        }
        plans.push(SoaPlan {
            root,
            arity: k,
            field_types,
            list_vregs,
            list_slots,
            elem_reads,
            elem_alias_to_read,
            elem_slots,
            append_fields,
            default_fields,
            init_elem_fields,
        });
    }

    if plans.is_empty() {
        return;
    }

    // Apply each SoA plan cleanly!
    for plan in plans {
        let k = plan.arity;
        // Map each list VReg -> K parallel scalar list VRegs.
        let mut list_vreg_map: HashMap<VReg, Vec<VReg>> = HashMap::new();
        for &lv in &plan.list_vregs {
            let mut fvs = Vec::with_capacity(k);
            for _ in 0..k {
                fvs.push(fresh_vreg(func, IrType::Ptr));
            }
            list_vreg_map.insert(lv, fvs);
        }
        // Map each list SlotId -> K parallel scalar list SlotIds.
        let mut list_slot_map: HashMap<SlotId, Vec<SlotId>> = HashMap::new();
        for &ls in &plan.list_slots {
            let base = func
                .slots
                .get(ls.0 as usize)
                .map(|(nm, _)| nm.clone())
                .unwrap_or_else(|| "soa".to_string());
            let mut fss = Vec::with_capacity(k);
            for f in 0..k {
                fss.push(fresh_slot(func, format!("{base}__soa{f}"), IrType::Ptr));
            }
            list_slot_map.insert(ls, fss);
        }
        // Map each (elem_root, field_idx) -> loaded scalar VReg.
        let mut elem_field_vregs: HashMap<(VReg, usize), VReg> = HashMap::new();
        for (&eroot, fields_used) in &plan.elem_reads {
            for &f in fields_used {
                elem_field_vregs.insert((eroot, f), fresh_vreg(func, plan.field_types[f]));
            }
        }

        for bi in 0..func.blocks.len() {
            let old = std::mem::take(&mut func.blocks[bi].insts);
            let mut new_insts = Vec::with_capacity(old.len() + 8);
            for (ii, inst) in old.into_iter().enumerate() {
                match inst {
                    IrInst::ListNew { dst, .. } if dst == plan.root => {
                        let fvs = &list_vreg_map[&dst];
                        for f in 0..k {
                            let elems: Vec<VReg> =
                                plan.init_elem_fields.iter().map(|ef| ef[f]).collect();
                            new_insts.push(IrInst::ListNew {
                                dst: fvs[f],
                                elems,
                            });
                        }
                    }
                    IrInst::Copy { dst, src } if plan.list_vregs.contains(&dst) => {
                        let dsts = &list_vreg_map[&dst];
                        let srcs = &list_vreg_map[&src];
                        for f in 0..k {
                            new_insts.push(IrInst::Copy {
                                dst: dsts[f],
                                src: srcs[f],
                            });
                        }
                    }
                    IrInst::StoreSlot { slot, val } if plan.list_slots.contains(&slot) => {
                        let dsts = &list_slot_map[&slot];
                        let srcs = &list_vreg_map[&val];
                        for f in 0..k {
                            new_insts.push(IrInst::StoreSlot {
                                slot: dsts[f],
                                val: srcs[f],
                            });
                        }
                    }
                    IrInst::LoadSlot { dst, slot } if plan.list_slots.contains(&slot) => {
                        let dsts = &list_vreg_map[&dst];
                        let srcs = &list_slot_map[&slot];
                        for f in 0..k {
                            new_insts.push(IrInst::LoadSlot {
                                dst: dsts[f],
                                slot: srcs[f],
                            });
                        }
                    }
                    IrInst::ListAppend { list, .. } if plan.list_vregs.contains(&list) => {
                        let flists = &list_vreg_map[&list];
                        let fvals = &plan.append_fields[&(bi, ii)];
                        for f in 0..k {
                            new_insts.push(IrInst::ListAppend {
                                list: flists[f],
                                val: fvals[f],
                            });
                        }
                    }
                    IrInst::ListLen { dst, list } if plan.list_vregs.contains(&list) => {
                        new_insts.push(IrInst::ListLen {
                            dst,
                            list: list_vreg_map[&list][0],
                        });
                    }
                    IrInst::AssertInBounds { list, idx, reason }
                        if plan.list_vregs.contains(&list) =>
                    {
                        new_insts.push(IrInst::AssertInBounds {
                            list: list_vreg_map[&list][0],
                            idx,
                            reason,
                        });
                    }
                    IrInst::ListGet { dst, list, idx } if plan.list_vregs.contains(&list) => {
                        let flists = &list_vreg_map[&list];
                        if let Some(fields_used) = plan.elem_reads.get(&dst) {
                            for &f in fields_used {
                                new_insts.push(IrInst::ListGet {
                                    dst: elem_field_vregs[&(dst, f)],
                                    list: flists[f],
                                    idx,
                                });
                            }
                        }
                    }
                    IrInst::ListGetOrDefault { dst, list, idx, .. }
                        if plan.list_vregs.contains(&list) =>
                    {
                        let flists = &list_vreg_map[&list];
                        let dfields = &plan.default_fields[&(bi, ii)];
                        if let Some(fields_used) = plan.elem_reads.get(&dst) {
                            for &f in fields_used {
                                new_insts.push(IrInst::ListGetOrDefault {
                                    dst: elem_field_vregs[&(dst, f)],
                                    list: flists[f],
                                    idx,
                                    default: dfields[f],
                                });
                            }
                        }
                    }
                    IrInst::Copy { dst, .. } if plan.elem_alias_to_read.contains_key(&dst) => {}
                    IrInst::StoreSlot { slot, .. } if plan.elem_slots.contains(&slot) => {}
                    IrInst::LoadSlot { dst, slot }
                        if plan.elem_slots.contains(&slot)
                            && plan.elem_alias_to_read.contains_key(&dst) => {}
                    IrInst::LoadField {
                        dst,
                        ptr,
                        field_idx,
                    } if plan.elem_alias_to_read.contains_key(&ptr) => {
                        let eroot = plan.elem_alias_to_read[&ptr];
                        new_insts.push(IrInst::Copy {
                            dst,
                            src: elem_field_vregs[&(eroot, field_idx as usize)],
                        });
                    }
                    other => new_insts.push(other),
                }
            }
            func.blocks[bi].insts = new_insts;
        }
        report.soa_lists_split += 1;
    }
}

/// Recognizes high-throughput vector/SIMD kernels from structured loops:
/// - `MatMulSum` (3-deep dense float matrix multiply accumulation, bit-exact IEEE-754)
/// - `ListDot` (contiguous integer and strict-zero-init IEEE-754 float dot products)
/// - `ListWeightedSum` (exact wrapping `i64` multi-list linear combinations, e.g., post-SoA scans)
/// - `SimdFloatBatch` (Form 1 outer/inner independent float chains and Form 2 single-loop SLP)
/// - `CoupledModSum` (2..=8 coupled affine modular recurrences sharing a modulus)
fn recognize_vector_kernels(func: &mut IrFunction, report: &mut OptimizationReport) {
    recognize_matmul_sum(func, report);
    recognize_list_dot(func, report);
    recognize_list_weighted_sum(func, report);
    recognize_simd_float_batch_nested(func, report);
    recognize_simd_float_batch_slp(func, report);
    recognize_coupled_mod_sum(func, report);
}

#[derive(Clone, Copy, Debug)]
enum SimpleLoopLimit {
    Const(i64),
    VReg(VReg),
    ListLenVReg(VReg),
    ListLenSlot(SlotId),
}

struct SimpleCountedLoop {
    preheader_idx: usize,
    header_idx: usize,
    body_idx: usize,
    header_id: BlockId,
    exit_bb: BlockId,
    iv_slot: SlotId,
    limit: SimpleLoopLimit,
}

fn next_block_id(func: &IrFunction) -> BlockId {
    BlockId(func.blocks.iter().map(|b| b.id.0).max().unwrap_or(0) + 1)
}

fn emit_simple_limit(func: &mut IrFunction, out: &mut Vec<IrInst>, limit: SimpleLoopLimit) -> VReg {
    match limit {
        SimpleLoopLimit::Const(c) => {
            let v = fresh_vreg(func, IrType::Int);
            out.push(IrInst::ConstInt { dst: v, value: c });
            v
        }
        SimpleLoopLimit::VReg(v) => v,
        SimpleLoopLimit::ListLenVReg(l) => {
            let v = fresh_vreg(func, IrType::Int);
            out.push(IrInst::ListLen { dst: v, list: l });
            v
        }
        SimpleLoopLimit::ListLenSlot(s) => {
            let lv = fresh_vreg(func, IrType::Ptr);
            out.push(IrInst::LoadSlot { dst: lv, slot: s });
            let v = fresh_vreg(func, IrType::Int);
            out.push(IrInst::ListLen { dst: v, list: lv });
            v
        }
    }
}

fn emit_max_zero_vreg(
    func: &mut IrFunction,
    out: &mut Vec<IrInst>,
    lim_v: VReg,
    lim_const: Option<i64>,
) -> VReg {
    if let Some(c) = lim_const {
        let v = fresh_vreg(func, IrType::Int);
        out.push(IrInst::ConstInt {
            dst: v,
            value: c.max(0),
        });
        return v;
    }
    let zero = fresh_vreg(func, IrType::Int);
    out.push(IrInst::ConstInt {
        dst: zero,
        value: 0,
    });
    let pos = fresh_vreg(func, IrType::Bool);
    out.push(IrInst::BinOp {
        dst: pos,
        op: IrBinOp::Gt,
        lhs: lim_v,
        rhs: zero,
    });
    let res = fresh_vreg(func, IrType::Int);
    out.push(IrInst::Select {
        dst: res,
        cond: pos,
        then_val: lim_v,
        else_val: zero,
    });
    res
}

/// Checks whether `slot` has a dominating `StoreSlot` in `start_b` (walking linear single-pred
/// blocks if not found in `start_b`) and returns its stored `VReg`.
fn find_slot_init_before(
    func: &IrFunction,
    preds: &[Vec<usize>],
    dom: &[Vec<bool>],
    slot: SlotId,
    start_b: usize,
) -> Option<VReg> {
    let mut cur = start_b;
    let mut seen = HashSet::new();
    for _ in 0..8 {
        if !seen.insert(cur) {
            break;
        }
        for inst in func.blocks[cur].insts.iter().rev() {
            if let IrInst::StoreSlot { slot: s, val } = *inst
                && s == slot
            {
                return Some(val);
            }
        }
        if preds[cur].len() == 1 {
            let p = preds[cur][0];
            if dom[cur][p] {
                cur = p;
                continue;
            }
        }
        break;
    }
    None
}

/// Collects simple single-block counted loops `iv = 0; while iv < limit { ... }` whose
/// header and body define no VRegs escaping outside `{header, body}`.
fn find_simple_counted_loops(
    func: &IrFunction,
    seen_headers: &HashSet<BlockId>,
) -> Vec<SimpleCountedLoop> {
    let n = func.blocks.len();
    if n < 3 {
        return Vec::new();
    }
    let indices = block_indices(func);
    let Some(&entry_idx) = indices.get(&BlockId(0)) else {
        return Vec::new();
    };
    let mut preds = vec![Vec::new(); n];
    for (i, blk) in func.blocks.iter().enumerate() {
        for succ in successors(&blk.term) {
            if let Some(&si) = indices.get(&succ) {
                preds[si].push(i);
            }
        }
    }
    let dom = compute_dominators(func, &indices, &preds);

    let mut def_counts: HashMap<VReg, usize> = HashMap::new();
    let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
    for &p in &func.param_vregs {
        *def_counts.entry(p).or_insert(0) += 1;
        def_block.insert(p, None);
    }
    for (bi, blk) in func.blocks.iter().enumerate() {
        for inst in &blk.insts {
            if let Some(d) = inst.dst() {
                *def_counts.entry(d).or_insert(0) += 1;
                def_block.insert(d, Some(bi));
            }
            match *inst {
                IrInst::ConstInt { dst, value } => {
                    const_ints.insert(dst, value);
                }
                IrInst::Copy { dst, src } => {
                    copy_src.insert(dst, src);
                }
                _ => {}
            }
        }
    }
    const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
    copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
    let resolve = |mut r: VReg| -> VReg {
        for _ in 0..16 {
            if let Some(&s) = copy_src.get(&r)
                && s != r
            {
                r = s;
            } else {
                break;
            }
        }
        r
    };

    let mut out = Vec::new();
    'hdr: for header_idx in 0..n {
        let header = &func.blocks[header_idx];
        if header.id == BlockId(0) || seen_headers.contains(&header.id) {
            continue;
        }
        let IrTerminator::Branch {
            cond,
            then_bb,
            else_bb,
        } = header.term
        else {
            continue;
        };
        let Some(&body_idx) = indices.get(&then_bb) else {
            continue;
        };
        if body_idx == header_idx
            || preds[body_idx].len() != 1
            || preds[body_idx][0] != header_idx
            || func.blocks[body_idx].term != IrTerminator::Jump(header.id)
            || preds[header_idx].len() != 2
        {
            continue;
        }
        let preheader_idx = if preds[header_idx][0] == body_idx {
            preds[header_idx][1]
        } else if preds[header_idx][1] == body_idx {
            preds[header_idx][0]
        } else {
            continue;
        };
        if func.blocks[preheader_idx].term != IrTerminator::Jump(header.id)
            || !dom[preheader_idx][entry_idx]
            || !dom[body_idx][header_idx]
        {
            continue;
        }

        // Parse header: only Nop, ConstInt, Copy, LoadSlot, ListLen, BinOp(Lt) allowed.
        let mut h_loads: HashMap<VReg, SlotId> = HashMap::new();
        let mut h_copies: HashMap<VReg, VReg> = HashMap::new();
        let mut h_consts: HashMap<VReg, i64> = HashMap::new();
        let mut h_lens: HashMap<VReg, VReg> = HashMap::new();
        let mut cond_cmp: Option<(VReg, VReg)> = None;
        for inst in &header.insts {
            match *inst {
                IrInst::Nop => {}
                IrInst::ConstInt { dst, value } => {
                    h_consts.insert(dst, value);
                }
                IrInst::Copy { dst, src } => {
                    h_copies.insert(dst, src);
                }
                IrInst::LoadSlot { dst, slot } => {
                    h_loads.insert(dst, slot);
                }
                IrInst::ListLen { dst, list } => {
                    h_lens.insert(dst, list);
                }
                IrInst::BinOp {
                    dst,
                    op: IrBinOp::Lt,
                    lhs,
                    rhs,
                } if dst == cond && !is_float_inst(&func.vreg_types, inst) => {
                    cond_cmp = Some((lhs, rhs));
                }
                _ => continue 'hdr,
            }
        }
        let Some((lhs_raw, rhs_raw)) = cond_cmp else {
            continue;
        };
        let res_h = |mut r: VReg| -> VReg {
            for _ in 0..16 {
                if let Some(&s) = h_copies.get(&r) {
                    r = s;
                } else if let Some(&s) = copy_src.get(&r) {
                    r = s;
                } else {
                    break;
                }
            }
            r
        };
        let lhs_r = res_h(lhs_raw);
        let rhs_r = res_h(rhs_raw);
        let Some(&iv_slot) = h_loads.get(&lhs_r) else {
            continue;
        };
        if func.slots.get(iv_slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
            continue;
        }
        let dom_pre = |r: VReg| -> bool {
            let rr = resolve(r);
            def_counts.get(&rr) == Some(&1)
                && match def_block.get(&rr) {
                    Some(None) => true,
                    Some(Some(db)) => dom[preheader_idx][*db],
                    None => false,
                }
        };
        let limit = if let Some(&c) = h_consts.get(&rhs_r).or_else(|| const_ints.get(&rhs_r)) {
            SimpleLoopLimit::Const(c)
        } else if let Some(&lv) = h_lens.get(&rhs_r) {
            let lvr = res_h(lv);
            if let Some(&ls) = h_loads.get(&lvr) {
                SimpleLoopLimit::ListLenSlot(ls)
            } else if dom_pre(lvr) {
                SimpleLoopLimit::ListLenVReg(lvr)
            } else {
                continue;
            }
        } else if dom_pre(rhs_r) && !is_float_vreg(&func.vreg_types, rhs_r) {
            SimpleLoopLimit::VReg(rhs_r)
        } else {
            continue;
        };

        // Verify `iv_slot` starts at constant 0 in preheader (no intervening store).
        let Some(init_v) = find_slot_init_before(func, &preds, &dom, iv_slot, preheader_idx) else {
            continue;
        };
        if const_ints.get(&resolve(init_v)) != Some(&0) {
            continue;
        }

        // Verify no VReg defined in header or body escapes outside {header, body}.
        let mut loop_defs: HashSet<VReg> = HashSet::new();
        for inst in &header.insts {
            if let Some(d) = inst.dst() {
                loop_defs.insert(d);
            }
        }
        for inst in &func.blocks[body_idx].insts {
            if let Some(d) = inst.dst() {
                loop_defs.insert(d);
            }
        }
        let escapes = func.blocks.iter().enumerate().any(|(bi, blk)| {
            if bi == header_idx || bi == body_idx {
                return false;
            }
            blk.insts
                .iter()
                .any(|inst| inst_operands_readonly(inst).iter().any(|r| loop_defs.contains(r)))
                || match blk.term {
                    IrTerminator::Branch { cond, .. } | IrTerminator::Return(Some(cond)) => {
                        loop_defs.contains(&cond)
                    }
                    _ => false,
                }
        });
        if escapes {
            continue;
        }

        out.push(SimpleCountedLoop {
            preheader_idx,
            header_idx,
            body_idx,
            header_id: header.id,
            exit_bb: else_bb,
            iv_slot,
            limit,
        });
    }
    out
}

/// Recognizes 3-deep dense float matrix multiply summation nests and guards them with an O(1)
/// runtime bounds check into `IrInst::MatMulSum` (bit-exact IEEE-754 order).
fn recognize_matmul_sum(func: &mut IrFunction, report: &mut OptimizationReport) {
    let mut seen_headers: HashSet<BlockId> = HashSet::new();
    for _ in 0..4 {
        let n = func.blocks.len();
        if n < 8 {
            break;
        }
        let indices = block_indices(func);
        let Some(&entry_idx) = indices.get(&BlockId(0)) else {
            break;
        };
        let mut preds = vec![Vec::new(); n];
        for (i, blk) in func.blocks.iter().enumerate() {
            for succ in successors(&blk.term) {
                if let Some(&si) = indices.get(&succ) {
                    preds[si].push(i);
                }
            }
        }
        let dom = compute_dominators(func, &indices, &preds);

        let mut def_counts: HashMap<VReg, usize> = HashMap::new();
        let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
        let mut const_ints: HashMap<VReg, i64> = HashMap::new();
        let mut const_floats: HashMap<VReg, u64> = HashMap::new();
        let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
        for &p in &func.param_vregs {
            *def_counts.entry(p).or_insert(0) += 1;
            def_block.insert(p, None);
        }
        for (bi, blk) in func.blocks.iter().enumerate() {
            for inst in &blk.insts {
                if let Some(d) = inst.dst() {
                    *def_counts.entry(d).or_insert(0) += 1;
                    def_block.insert(d, Some(bi));
                }
                match *inst {
                    IrInst::ConstInt { dst, value } => {
                        const_ints.insert(dst, value);
                    }
                    IrInst::ConstFloat { dst, bits } => {
                        const_floats.insert(dst, bits);
                    }
                    IrInst::Copy { dst, src } => {
                        copy_src.insert(dst, src);
                    }
                    _ => {}
                }
            }
        }
        const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
        const_floats.retain(|r, _| def_counts.get(r) == Some(&1));
        copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
        let resolve = |mut r: VReg| -> VReg {
            for _ in 0..16 {
                if let Some(&s) = copy_src.get(&r)
                    && s != r
                {
                    r = s;
                } else {
                    break;
                }
            }
            r
        };

        // Helper: parse simple `LoadSlot(slot) < bound` header block.
        let parse_hdr = |h_idx: usize, pre_idx: usize| -> Option<(SlotId, SimpleLoopLimit, usize, BlockId)> {
            let h = &func.blocks[h_idx];
            let IrTerminator::Branch {
                cond,
                then_bb,
                else_bb,
            } = h.term
            else {
                return None;
            };
            let &then_idx = indices.get(&then_bb)?;
            let mut h_loads: HashMap<VReg, SlotId> = HashMap::new();
            let mut h_consts: HashMap<VReg, i64> = HashMap::new();
            let mut cmp: Option<(VReg, VReg)> = None;
            for inst in &h.insts {
                match *inst {
                    IrInst::Nop | IrInst::Copy { .. } => {}
                    IrInst::LoadSlot { dst, slot } => {
                        h_loads.insert(dst, slot);
                    }
                    IrInst::ConstInt { dst, value } => {
                        h_consts.insert(dst, value);
                    }
                    IrInst::BinOp {
                        dst,
                        op: IrBinOp::Lt,
                        lhs,
                        rhs,
                    } if dst == cond && !is_float_inst(&func.vreg_types, inst) => {
                        cmp = Some((lhs, rhs));
                    }
                    _ => return None,
                }
            }
            let (l, r) = cmp?;
            let lr = resolve(l);
            let rr = resolve(r);
            let &slot = h_loads.get(&lr)?;
            if func.slots.get(slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
                return None;
            }
            let lim = if let Some(&c) = h_consts.get(&rr).or_else(|| const_ints.get(&rr)) {
                SimpleLoopLimit::Const(c)
            } else if def_counts.get(&rr) == Some(&1)
                && match def_block.get(&rr) {
                    Some(None) => true,
                    Some(Some(db)) => dom[pre_idx][*db],
                    None => false,
                }
                && !is_float_vreg(&func.vreg_types, rr)
            {
                SimpleLoopLimit::VReg(rr)
            } else {
                return None;
            };
            Some((slot, lim, then_idx, else_bb))
        };

        #[derive(Clone, Copy)]
        enum ListRef {
            VReg(VReg),
            Slot(SlotId),
        }

        struct MatMulPlan {
            outer_pre_idx: usize,
            outer_head_id: BlockId,
            outer_exit_bb: BlockId,
            row_slot: SlotId,
            total_slot: SlotId,
            a: ListRef,
            b: ListRef,
            rows: SimpleLoopLimit,
            inner: SimpleLoopLimit,
            cols: SimpleLoopLimit,
        }

        let mut plan: Option<MatMulPlan> = None;

        'outer: for outer_head_idx in 0..n {
            let outer_head_id = func.blocks[outer_head_idx].id;
            if outer_head_id == BlockId(0)
                || seen_headers.contains(&outer_head_id)
                || preds[outer_head_idx].len() != 2
            {
                continue;
            }
            // Identify preheader and mid_exit (latch) of outer loop.
            let (p0, p1) = (preds[outer_head_idx][0], preds[outer_head_idx][1]);
            let (outer_pre_idx, mid_exit_idx) = if dom[p1][outer_head_idx] && !dom[p0][outer_head_idx]
            {
                (p0, p1)
            } else if dom[p0][outer_head_idx] && !dom[p1][outer_head_idx] {
                (p1, p0)
            } else {
                continue;
            };
            if func.blocks[outer_pre_idx].term != IrTerminator::Jump(outer_head_id)
                || func.blocks[mid_exit_idx].term != IrTerminator::Jump(outer_head_id)
                || !dom[outer_pre_idx][entry_idx]
            {
                continue;
            }
            let Some((row_slot, rows_lim, outer_body_idx, outer_exit_bb)) =
                parse_hdr(outer_head_idx, outer_pre_idx)
            else {
                continue;
            };
            if preds[outer_body_idx] != vec![outer_head_idx] {
                continue;
            }
            let IrTerminator::Jump(mid_head_id) = func.blocks[outer_body_idx].term else {
                continue;
            };
            let Some(&mid_head_idx) = indices.get(&mid_head_id) else {
                continue;
            };
            if preds[mid_head_idx].len() != 2 {
                continue;
            }
            let inner_exit_idx = if preds[mid_head_idx][0] == outer_body_idx {
                preds[mid_head_idx][1]
            } else if preds[mid_head_idx][1] == outer_body_idx {
                preds[mid_head_idx][0]
            } else {
                continue;
            };
            if func.blocks[inner_exit_idx].term != IrTerminator::Jump(mid_head_id)
                || !dom[inner_exit_idx][mid_head_idx]
            {
                continue;
            }
            let Some((col_slot, cols_lim, mid_body_idx, mid_exit_bb)) =
                parse_hdr(mid_head_idx, outer_pre_idx)
            else {
                continue;
            };
            if indices.get(&mid_exit_bb) != Some(&mid_exit_idx)
                || preds[mid_exit_idx] != vec![mid_head_idx]
                || preds[mid_body_idx] != vec![mid_head_idx]
                || col_slot == row_slot
            {
                continue;
            }
            let IrTerminator::Jump(inner_head_id) = func.blocks[mid_body_idx].term else {
                continue;
            };
            let Some(&inner_head_idx) = indices.get(&inner_head_id) else {
                continue;
            };
            if preds[inner_head_idx].len() != 2 {
                continue;
            }
            let inner_body_idx = if preds[inner_head_idx][0] == mid_body_idx {
                preds[inner_head_idx][1]
            } else if preds[inner_head_idx][1] == mid_body_idx {
                preds[inner_head_idx][0]
            } else {
                continue;
            };
            if func.blocks[inner_body_idx].term != IrTerminator::Jump(inner_head_id)
                || preds[inner_body_idx] != vec![inner_head_idx]
            {
                continue;
            }
            let Some((k_slot, inner_lim, inner_then_idx, inner_exit_bb)) =
                parse_hdr(inner_head_idx, outer_pre_idx)
            else {
                continue;
            };
            if inner_then_idx != inner_body_idx
                || indices.get(&inner_exit_bb) != Some(&inner_exit_idx)
                || preds[inner_exit_idx] != vec![inner_head_idx]
                || k_slot == row_slot
                || k_slot == col_slot
            {
                continue;
            }

            let nest_blocks: HashSet<usize> = HashSet::from([
                outer_head_idx,
                outer_body_idx,
                mid_head_idx,
                mid_body_idx,
                inner_head_idx,
                inner_body_idx,
                inner_exit_idx,
                mid_exit_idx,
            ]);
            if nest_blocks.len() != 8 {
                continue;
            }

            // Ensure no VReg defined in the nest escapes outside the nest.
            let mut nest_defs: HashSet<VReg> = HashSet::new();
            for &bi in &nest_blocks {
                for inst in &func.blocks[bi].insts {
                    if let Some(d) = inst.dst() {
                        nest_defs.insert(d);
                    }
                }
            }
            let escapes = func.blocks.iter().enumerate().any(|(bi, blk)| {
                if nest_blocks.contains(&bi) {
                    return false;
                }
                blk.insts
                    .iter()
                    .any(|inst| inst_operands_readonly(inst).iter().any(|r| nest_defs.contains(r)))
                    || match blk.term {
                        IrTerminator::Branch { cond, .. } | IrTerminator::Return(Some(cond)) => {
                            nest_defs.contains(&cond)
                        }
                        _ => false,
                    }
            });
            if escapes {
                continue;
            }

            // Check outer init: `row_slot == 0`.
            let Some(row_init) = find_slot_init_before(func, &preds, &dom, row_slot, outer_pre_idx)
            else {
                continue;
            };
            if const_ints.get(&resolve(row_init)) != Some(&0) {
                continue;
            }

            // Check `mid_exit` ONLY increments `row_slot = row_slot + 1`.
            let check_single_inc = |bi: usize, target_slot: SlotId| -> bool {
                let mut loads: HashMap<VReg, SlotId> = HashMap::new();
                let mut inc_ok: HashSet<VReg> = HashSet::new();
                let mut stored = false;
                for inst in &func.blocks[bi].insts {
                    match *inst {
                        IrInst::Nop | IrInst::ConstInt { .. } | IrInst::Copy { .. } => {}
                        IrInst::LoadSlot { dst, slot } => {
                            loads.insert(dst, slot);
                        }
                        IrInst::BinOp {
                            dst,
                            op: IrBinOp::Add,
                            lhs,
                            rhs,
                        } if !is_float_inst(&func.vreg_types, inst) => {
                            let lr = resolve(lhs);
                            let rr = resolve(rhs);
                            if (loads.get(&lr) == Some(&target_slot) && const_ints.get(&rr) == Some(&1))
                                || (loads.get(&rr) == Some(&target_slot)
                                    && const_ints.get(&lr) == Some(&1))
                            {
                                inc_ok.insert(dst);
                            }
                        }
                        IrInst::StoreSlot { slot, val } if slot == target_slot && !stored => {
                            if inc_ok.contains(&resolve(val)) {
                                stored = true;
                            } else {
                                return false;
                            }
                        }
                        _ => return false,
                    }
                }
                stored
            };
            if !check_single_inc(mid_exit_idx, row_slot) {
                continue;
            }

            // Check `inner_exit` updates ONLY `total_slot = total_slot + sum_slot` and `col_slot = col_slot + 1`.
            let mut ie_loads: HashMap<VReg, SlotId> = HashMap::new();
            let mut ie_col_inc: HashSet<VReg> = HashSet::new();
            let mut ie_total_add: HashMap<VReg, (SlotId, SlotId)> = HashMap::new();
            let mut total_slot_opt: Option<SlotId> = None;
            let mut sum_slot_opt: Option<SlotId> = None;
            let mut ie_col_stored = false;
            for inst in &func.blocks[inner_exit_idx].insts {
                match *inst {
                    IrInst::Nop | IrInst::ConstInt { .. } | IrInst::Copy { .. } => {}
                    IrInst::LoadSlot { dst, slot } => {
                        ie_loads.insert(dst, slot);
                    }
                    IrInst::BinOp {
                        dst,
                        op: IrBinOp::Add,
                        lhs,
                        rhs,
                    } => {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        if is_float_inst(&func.vreg_types, inst) {
                            if let (Some(&sa), Some(&sb)) = (ie_loads.get(&lr), ie_loads.get(&rr)) {
                                ie_total_add.insert(dst, (sa, sb));
                            }
                        } else if (ie_loads.get(&lr) == Some(&col_slot)
                            && const_ints.get(&rr) == Some(&1))
                            || (ie_loads.get(&rr) == Some(&col_slot)
                                && const_ints.get(&lr) == Some(&1))
                        {
                            ie_col_inc.insert(dst);
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        let vr = resolve(val);
                        if slot == col_slot && !ie_col_stored && ie_col_inc.contains(&vr) {
                            ie_col_stored = true;
                        } else if total_slot_opt.is_none()
                            && func.slots.get(slot.0 as usize).map(|(_, t)| *t)
                                == Some(IrType::Float)
                            && let Some(&(sa, sb)) = ie_total_add.get(&vr)
                        {
                            if sa == slot && sb != slot {
                                total_slot_opt = Some(slot);
                                sum_slot_opt = Some(sb);
                            } else if sb == slot && sa != slot {
                                total_slot_opt = Some(slot);
                                sum_slot_opt = Some(sa);
                            } else {
                                continue 'outer;
                            }
                        } else {
                            continue 'outer;
                        }
                    }
                    _ => continue 'outer,
                }
            }
            let (Some(total_slot), Some(sum_slot)) = (total_slot_opt, sum_slot_opt) else {
                continue;
            };
            if !ie_col_stored || sum_slot == total_slot {
                continue;
            }
            // Verify `total_slot` starts at `+0.0` before outer loop!
            let Some(tot_init) =
                find_slot_init_before(func, &preds, &dom, total_slot, outer_pre_idx)
            else {
                continue;
            };
            if const_floats.get(&resolve(tot_init)) != Some(&0u64) {
                continue;
            }

            // Helper: check limit equality (constant or same VReg).
            let matches_limit = |v: VReg, lim: SimpleLoopLimit| -> bool {
                let vr = resolve(v);
                match lim {
                    SimpleLoopLimit::Const(c) => const_ints.get(&vr) == Some(&c),
                    SimpleLoopLimit::VReg(lv) => vr == resolve(lv),
                    _ => false,
                }
            };

            // Symbolically evaluate `outer_body`, `mid_body`, and `inner_body` (handles LICM-hoisted
            // `row * K` and `col` / `row` / `k` loads cleanly!).
            #[derive(Clone, Copy)]
            enum MmSym {
                Row,
                Col,
                K,
                RowMulK,
                KMulC,
                RowIdxA, // row * K + k
                ColIdxB, // k * C + col
                Sum,
                ElemA(ListRef),
                ElemB(ListRef),
                Prod(ListRef, ListRef),
                SumNext(ListRef, ListRef),
                KNext,
                ListPtr(ListRef),
                Other,
            }

            let mut sym: HashMap<VReg, MmSym> = HashMap::new();
            let mut col_init_ok = false;
            let mut k_init_ok = false;
            let mut sum_init_ok = false;
            let nest_written_slots: HashSet<SlotId> =
                HashSet::from([row_slot, col_slot, k_slot, sum_slot, total_slot]);

            // Validate `outer_body`: only initializes `col_slot = 0` plus pure hoisted ops.
            for inst in &func.blocks[outer_body_idx].insts {
                match *inst {
                    IrInst::Nop | IrInst::ConstInt { .. } | IrInst::ConstFloat { .. } => {}
                    IrInst::Copy { dst, src } => {
                        if let Some(&s) = sym.get(&resolve(src)) {
                            sym.insert(dst, s);
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if slot == row_slot {
                            sym.insert(dst, MmSym::Row);
                        } else if !nest_written_slots.contains(&slot)
                            && func.slots.get(slot.0 as usize).map(|(_, t)| *t) == Some(IrType::Ptr)
                        {
                            sym.insert(dst, MmSym::ListPtr(ListRef::Slot(slot)));
                        }
                    }
                    IrInst::BinOp {
                        dst,
                        op: IrBinOp::Mul,
                        lhs,
                        rhs,
                    } if !is_float_inst(&func.vreg_types, inst) => {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        if (matches!(sym.get(&lr), Some(MmSym::Row)) && matches_limit(rr, inner_lim))
                            || (matches!(sym.get(&rr), Some(MmSym::Row))
                                && matches_limit(lr, inner_lim))
                        {
                            sym.insert(dst, MmSym::RowMulK);
                        }
                    }
                    IrInst::StoreSlot { slot, val } if slot == col_slot && !col_init_ok => {
                        if const_ints.get(&resolve(val)) == Some(&0) {
                            col_init_ok = true;
                        } else {
                            continue 'outer;
                        }
                    }
                    _ => continue 'outer,
                }
            }
            if !col_init_ok {
                continue;
            }

            // Validate `mid_body`: only initializes `k_slot = 0` and `sum_slot = +0.0` plus pure ops.
            for inst in &func.blocks[mid_body_idx].insts {
                match *inst {
                    IrInst::Nop | IrInst::ConstInt { .. } | IrInst::ConstFloat { .. } => {}
                    IrInst::Copy { dst, src } => {
                        if let Some(&s) = sym.get(&resolve(src)) {
                            sym.insert(dst, s);
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if slot == row_slot {
                            sym.insert(dst, MmSym::Row);
                        } else if slot == col_slot {
                            sym.insert(dst, MmSym::Col);
                        } else if !nest_written_slots.contains(&slot)
                            && func.slots.get(slot.0 as usize).map(|(_, t)| *t) == Some(IrType::Ptr)
                        {
                            sym.insert(dst, MmSym::ListPtr(ListRef::Slot(slot)));
                        }
                    }
                    IrInst::BinOp {
                        dst,
                        op: IrBinOp::Mul,
                        lhs,
                        rhs,
                    } if !is_float_inst(&func.vreg_types, inst) => {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        if (matches!(sym.get(&lr), Some(MmSym::Row)) && matches_limit(rr, inner_lim))
                            || (matches!(sym.get(&rr), Some(MmSym::Row))
                                && matches_limit(lr, inner_lim))
                        {
                            sym.insert(dst, MmSym::RowMulK);
                        }
                    }
                    IrInst::StoreSlot { slot, val } if slot == k_slot && !k_init_ok => {
                        if const_ints.get(&resolve(val)) == Some(&0) {
                            k_init_ok = true;
                        } else {
                            continue 'outer;
                        }
                    }
                    IrInst::StoreSlot { slot, val } if slot == sum_slot && !sum_init_ok => {
                        if const_floats.get(&resolve(val)) == Some(&0u64) {
                            sum_init_ok = true;
                        } else {
                            continue 'outer;
                        }
                    }
                    _ => continue 'outer,
                }
            }
            if !k_init_ok || !sum_init_ok {
                continue;
            }

            // Resolve a list operand inside `inner_body` to a `ListRef` invariant across the nest.
            let resolve_list_ref = |r: VReg, sym: &HashMap<VReg, MmSym>| -> Option<ListRef> {
                let rr = resolve(r);
                if let Some(&MmSym::ListPtr(lr)) = sym.get(&rr) {
                    return Some(lr);
                }
                if def_counts.get(&rr) == Some(&1)
                    && match def_block.get(&rr) {
                        Some(None) => true,
                        Some(Some(db)) => dom[outer_pre_idx][*db],
                        None => false,
                    }
                {
                    return Some(ListRef::VReg(rr));
                }
                None
            };

            // Validate `inner_body`: `sum = sum + a[row*K + k] * b[k*C + col]; k = k + 1`.
            let mut k_stored = false;
            let mut sum_stored: Option<(ListRef, ListRef)> = None;
            for inst in &func.blocks[inner_body_idx].insts {
                match *inst {
                    IrInst::Nop | IrInst::ConstInt { .. } | IrInst::ConstFloat { .. } => {}
                    IrInst::Copy { dst, src } => {
                        if let Some(&s) = sym.get(&resolve(src)) {
                            sym.insert(dst, s);
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if slot == row_slot {
                            sym.insert(dst, MmSym::Row);
                        } else if slot == col_slot {
                            sym.insert(dst, MmSym::Col);
                        } else if slot == k_slot {
                            sym.insert(dst, MmSym::K);
                        } else if slot == sum_slot {
                            sym.insert(dst, MmSym::Sum);
                        } else if !nest_written_slots.contains(&slot)
                            && func.slots.get(slot.0 as usize).map(|(_, t)| *t) == Some(IrType::Ptr)
                        {
                            sym.insert(dst, MmSym::ListPtr(ListRef::Slot(slot)));
                        } else {
                            continue 'outer;
                        }
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        let ls = sym.get(&lr).copied().unwrap_or(MmSym::Other);
                        let rs = sym.get(&rr).copied().unwrap_or(MmSym::Other);
                        if !is_float_inst(&func.vreg_types, inst) {
                            match op {
                                IrBinOp::Mul => {
                                    if (matches!(ls, MmSym::Row) && matches_limit(rr, inner_lim))
                                        || (matches!(rs, MmSym::Row) && matches_limit(lr, inner_lim))
                                    {
                                        sym.insert(dst, MmSym::RowMulK);
                                    } else if (matches!(ls, MmSym::K) && matches_limit(rr, cols_lim))
                                        || (matches!(rs, MmSym::K) && matches_limit(lr, cols_lim))
                                    {
                                        sym.insert(dst, MmSym::KMulC);
                                    } else {
                                        continue 'outer;
                                    }
                                }
                                IrBinOp::Add => {
                                    if matches!((ls, rs), (MmSym::RowMulK, MmSym::K) | (MmSym::K, MmSym::RowMulK)) {
                                        sym.insert(dst, MmSym::RowIdxA);
                                    } else if matches!((ls, rs), (MmSym::KMulC, MmSym::Col) | (MmSym::Col, MmSym::KMulC)) {
                                        sym.insert(dst, MmSym::ColIdxB);
                                    } else if (matches!(ls, MmSym::K) && const_ints.get(&rr) == Some(&1))
                                        || (matches!(rs, MmSym::K) && const_ints.get(&lr) == Some(&1))
                                    {
                                        sym.insert(dst, MmSym::KNext);
                                    } else {
                                        continue 'outer;
                                    }
                                }
                                _ => continue 'outer,
                            }
                        } else {
                            match op {
                                IrBinOp::Mul => match (ls, rs) {
                                    (MmSym::ElemA(la), MmSym::ElemB(lb))
                                    | (MmSym::ElemB(lb), MmSym::ElemA(la)) => {
                                        sym.insert(dst, MmSym::Prod(la, lb));
                                    }
                                    _ => continue 'outer,
                                },
                                IrBinOp::Add => match (ls, rs) {
                                    (MmSym::Sum, MmSym::Prod(la, lb))
                                    | (MmSym::Prod(la, lb), MmSym::Sum) => {
                                        sym.insert(dst, MmSym::SumNext(la, lb));
                                    }
                                    _ => continue 'outer,
                                },
                                _ => continue 'outer,
                            }
                        }
                    }
                    IrInst::ListGet { dst, list, idx }
                    | IrInst::ListGetOrDefault { dst, list, idx, .. } => {
                        if func.vreg_types.get(dst.0 as usize) != Some(&IrType::Float) {
                            continue 'outer;
                        }
                        let Some(lref) = resolve_list_ref(list, &sym) else {
                            continue 'outer;
                        };
                        match sym.get(&resolve(idx)).copied() {
                            Some(MmSym::RowIdxA) => {
                                sym.insert(dst, MmSym::ElemA(lref));
                            }
                            Some(MmSym::ColIdxB) => {
                                sym.insert(dst, MmSym::ElemB(lref));
                            }
                            _ => continue 'outer,
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        let vr = resolve(val);
                        if slot == k_slot
                            && !k_stored
                            && matches!(sym.get(&vr), Some(MmSym::KNext))
                        {
                            k_stored = true;
                        } else if slot == sum_slot
                            && sum_stored.is_none()
                            && let Some(&MmSym::SumNext(la, lb)) = sym.get(&vr)
                        {
                            sum_stored = Some((la, lb));
                        } else {
                            continue 'outer;
                        }
                    }
                    _ => continue 'outer,
                }
            }
            let Some((a_ref, b_ref)) = sum_stored else {
                continue;
            };
            if !k_stored {
                continue;
            }

            // Verify `col_slot`, `k_slot`, `sum_slot` are dead outside the nest.
            let inner_slots_live_outside = func.blocks.iter().enumerate().any(|(bi, blk)| {
                if nest_blocks.contains(&bi) {
                    return false;
                }
                blk.insts.iter().any(|inst| {
                    matches!(
                        *inst,
                        IrInst::LoadSlot { slot, .. }
                            if slot == col_slot || slot == k_slot || slot == sum_slot
                    )
                })
            });
            if inner_slots_live_outside {
                continue;
            }

            plan = Some(MatMulPlan {
                outer_pre_idx,
                outer_head_id,
                outer_exit_bb,
                row_slot,
                total_slot,
                a: a_ref,
                b: b_ref,
                rows: rows_lim,
                inner: inner_lim,
                cols: cols_lim,
            });
            break;
        }

        let Some(p) = plan else {
            break;
        };
        seen_headers.insert(p.outer_head_id);

        // Emit O(1) runtime guard in `outer_preheader` branching to `fast_bb` or fallback `outer_head_id`.
        let fast_bb = next_block_id(func);
        let mut pre_add = Vec::new();
        let rows_v = emit_simple_limit(func, &mut pre_add, p.rows);
        let inner_v = emit_simple_limit(func, &mut pre_add, p.inner);
        let cols_v = emit_simple_limit(func, &mut pre_add, p.cols);
        let a_v = match p.a {
            ListRef::VReg(v) => v,
            ListRef::Slot(s) => {
                let v = fresh_vreg(func, IrType::Ptr);
                pre_add.push(IrInst::LoadSlot { dst: v, slot: s });
                v
            }
        };
        let b_v = match p.b {
            ListRef::VReg(v) => v,
            ListRef::Slot(s) => {
                let v = fresh_vreg(func, IrType::Ptr);
                pre_add.push(IrInst::LoadSlot { dst: v, slot: s });
                v
            }
        };
        let zero = fresh_vreg(func, IrType::Int);
        pre_add.push(IrInst::ConstInt {
            dst: zero,
            value: 0,
        });
        let max_dim = fresh_vreg(func, IrType::Int);
        pre_add.push(IrInst::ConstInt {
            dst: max_dim,
            value: 1_000_000,
        });

        let emit_and = |func: &mut IrFunction, a: VReg, b: VReg, out: &mut Vec<IrInst>| -> VReg {
            let d = fresh_vreg(func, IrType::Bool);
            out.push(IrInst::BinOp {
                dst: d,
                op: IrBinOp::And,
                lhs: a,
                rhs: b,
            });
            d
        };
        let r_gt0 = fresh_vreg(func, IrType::Bool);
        pre_add.push(IrInst::BinOp { dst: r_gt0, op: IrBinOp::Gt, lhs: rows_v, rhs: zero });
        let k_gt0 = fresh_vreg(func, IrType::Bool);
        pre_add.push(IrInst::BinOp { dst: k_gt0, op: IrBinOp::Gt, lhs: inner_v, rhs: zero });
        let c_gt0 = fresh_vreg(func, IrType::Bool);
        pre_add.push(IrInst::BinOp { dst: c_gt0, op: IrBinOp::Gt, lhs: cols_v, rhs: zero });
        let r_le = fresh_vreg(func, IrType::Bool);
        pre_add.push(IrInst::BinOp { dst: r_le, op: IrBinOp::Lte, lhs: rows_v, rhs: max_dim });
        let k_le = fresh_vreg(func, IrType::Bool);
        pre_add.push(IrInst::BinOp { dst: k_le, op: IrBinOp::Lte, lhs: inner_v, rhs: max_dim });
        let c_le = fresh_vreg(func, IrType::Bool);
        pre_add.push(IrInst::BinOp { dst: c_le, op: IrBinOp::Lte, lhs: cols_v, rhs: max_dim });

        let mut ok_dims = emit_and(func, r_gt0, k_gt0, &mut pre_add);
        ok_dims = emit_and(func, ok_dims, c_gt0, &mut pre_add);
        ok_dims = emit_and(func, ok_dims, r_le, &mut pre_add);
        ok_dims = emit_and(func, ok_dims, k_le, &mut pre_add);
        ok_dims = emit_and(func, ok_dims, c_le, &mut pre_add);

        // Guard block 2 checks `a.len >= rows * inner && b.len >= inner * cols` only after dim bounds pass.
        let len_chk_bb = BlockId(fast_bb.0 + 1);
        let mut len_insts = Vec::new();
        let rk = fresh_vreg(func, IrType::Int);
        len_insts.push(IrInst::BinOp { dst: rk, op: IrBinOp::Mul, lhs: rows_v, rhs: inner_v });
        let kc = fresh_vreg(func, IrType::Int);
        len_insts.push(IrInst::BinOp { dst: kc, op: IrBinOp::Mul, lhs: inner_v, rhs: cols_v });
        let la = fresh_vreg(func, IrType::Int);
        len_insts.push(IrInst::ListLen { dst: la, list: a_v });
        let lb = fresh_vreg(func, IrType::Int);
        len_insts.push(IrInst::ListLen { dst: lb, list: b_v });
        let a_ok = fresh_vreg(func, IrType::Bool);
        len_insts.push(IrInst::BinOp { dst: a_ok, op: IrBinOp::Gte, lhs: la, rhs: rk });
        let b_ok = fresh_vreg(func, IrType::Bool);
        len_insts.push(IrInst::BinOp { dst: b_ok, op: IrBinOp::Gte, lhs: lb, rhs: kc });
        let both_ok = emit_and(func, a_ok, b_ok, &mut len_insts);

        let mm_res = fresh_vreg(func, IrType::Float);
        let fast_insts = vec![
            IrInst::MatMulSum {
                dst: mm_res,
                a: a_v,
                b: b_v,
                rows: rows_v,
                inner: inner_v,
                cols: cols_v,
            },
            IrInst::StoreSlot {
                slot: p.total_slot,
                val: mm_res,
            },
            IrInst::StoreSlot {
                slot: p.row_slot,
                val: rows_v,
            },
        ];

        func.blocks[p.outer_pre_idx].insts.extend(pre_add);
        func.blocks[p.outer_pre_idx].term = IrTerminator::Branch {
            cond: ok_dims,
            then_bb: len_chk_bb,
            else_bb: p.outer_head_id,
        };
        func.blocks.push(IrBlock {
            id: len_chk_bb,
            label: "matmul_len_chk".into(),
            insts: len_insts,
            term: IrTerminator::Branch {
                cond: both_ok,
                then_bb: fast_bb,
                else_bb: p.outer_head_id,
            },
        });
        func.blocks.push(IrBlock {
            id: fast_bb,
            label: "matmul_fast".into(),
            insts: fast_insts,
            term: IrTerminator::Jump(p.outer_exit_bb),
        });
        report.vector_kernels_recognized += 1;
    }
}

/// Recognizes contiguous dot-product loops `for j = 0..lim { acc += lhs[j] * rhs[j] }`
/// into `IrInst::ListDot` (exact wrapping `i64`, and strict left-to-right IEEE-754 `f64` when
/// `acc` is initialized to `+0.0`).
fn recognize_list_dot(func: &mut IrFunction, report: &mut OptimizationReport) {
    let mut seen_headers: HashSet<BlockId> = HashSet::new();
    for _ in 0..8 {
        let loops = find_simple_counted_loops(func, &seen_headers);
        if loops.is_empty() {
            break;
        }
        let n = func.blocks.len();
        let indices = block_indices(func);
        let mut preds = vec![Vec::new(); n];
        for (i, blk) in func.blocks.iter().enumerate() {
            for succ in successors(&blk.term) {
                if let Some(&si) = indices.get(&succ) {
                    preds[si].push(i);
                }
            }
        }
        let dom = compute_dominators(func, &indices, &preds);

        let mut def_counts: HashMap<VReg, usize> = HashMap::new();
        let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
        let mut const_ints: HashMap<VReg, i64> = HashMap::new();
        let mut const_floats: HashMap<VReg, u64> = HashMap::new();
        let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
        for &p in &func.param_vregs {
            *def_counts.entry(p).or_insert(0) += 1;
            def_block.insert(p, None);
        }
        for (bi, blk) in func.blocks.iter().enumerate() {
            for inst in &blk.insts {
                if let Some(d) = inst.dst() {
                    *def_counts.entry(d).or_insert(0) += 1;
                    def_block.insert(d, Some(bi));
                }
                match *inst {
                    IrInst::ConstInt { dst, value } => {
                        const_ints.insert(dst, value);
                    }
                    IrInst::ConstFloat { dst, bits } => {
                        const_floats.insert(dst, bits);
                    }
                    IrInst::Copy { dst, src } => {
                        copy_src.insert(dst, src);
                    }
                    _ => {}
                }
            }
        }
        const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
        const_floats.retain(|r, _| def_counts.get(r) == Some(&1));
        copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
        let resolve = |mut r: VReg| -> VReg {
            for _ in 0..16 {
                if let Some(&s) = copy_src.get(&r)
                    && s != r
                {
                    r = s;
                } else {
                    break;
                }
            }
            r
        };

        #[derive(Clone, Copy)]
        enum ListSrc {
            VReg(VReg),
            Slot(SlotId),
        }

        struct DotPlan {
            lp: SimpleCountedLoop,
            acc_slot: SlotId,
            lhs: ListSrc,
            rhs: ListSrc,
            is_float: bool,
            needs_bounds_guard: bool,
        }

        let mut chosen: Option<DotPlan> = None;

        'lp: for lp in loops {
            let body = &func.blocks[lp.body_idx];
            if body.insts.is_empty() || body.insts.len() > 40 {
                continue;
            }
            let mut store_counts: HashMap<SlotId, usize> = HashMap::new();
            for inst in &body.insts {
                if let IrInst::StoreSlot { slot, .. } = *inst {
                    *store_counts.entry(slot).or_insert(0) += 1;
                }
            }
            if store_counts.len() != 2
                || store_counts.get(&lp.iv_slot) != Some(&1)
                || store_counts.values().any(|&c| c != 1)
            {
                continue;
            }
            let acc_slot = *store_counts
                .keys()
                .find(|&&s| s != lp.iv_slot)
                .unwrap();
            let acc_ty = func.slots.get(acc_slot.0 as usize).map(|(_, t)| *t);
            let is_float = match acc_ty {
                Some(IrType::Int) => false,
                Some(IrType::Float) => true,
                _ => continue,
            };
            if is_float {
                let Some(acc_init) =
                    find_slot_init_before(func, &preds, &dom, acc_slot, lp.preheader_idx)
                else {
                    continue;
                };
                if const_floats.get(&resolve(acc_init)) != Some(&0u64) {
                    continue;
                }
            }

            #[derive(Clone, Copy)]
            enum DotSym {
                Iv,
                IvNext,
                Acc,
                List(ListSrc),
                Elem(ListSrc, bool), // (list, needs_guard)
                Prod(ListSrc, ListSrc, bool),
                AccNext(ListSrc, ListSrc, bool),
                Other,
            }

            let mut sym: HashMap<VReg, DotSym> = HashMap::new();
            let mut iv_ok = false;
            let mut acc_res: Option<(ListSrc, ListSrc, bool)> = None;

            let dom_pre = |r: VReg| -> bool {
                let rr = resolve(r);
                def_counts.get(&rr) == Some(&1)
                    && match def_block.get(&rr) {
                        Some(None) => true,
                        Some(Some(db)) => dom[lp.preheader_idx][*db],
                        None => false,
                    }
            };

            for inst in &body.insts {
                match *inst {
                    IrInst::Nop | IrInst::ConstInt { .. } | IrInst::ConstFloat { .. } => {}
                    IrInst::Copy { dst, src } => {
                        if let Some(&s) = sym.get(&resolve(src)) {
                            sym.insert(dst, s);
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if slot == lp.iv_slot {
                            sym.insert(dst, DotSym::Iv);
                        } else if slot == acc_slot {
                            sym.insert(dst, DotSym::Acc);
                        } else if func.slots.get(slot.0 as usize).map(|(_, t)| *t)
                            == Some(IrType::Ptr)
                        {
                            sym.insert(dst, DotSym::List(ListSrc::Slot(slot)));
                        } else {
                            continue 'lp;
                        }
                    }
                    IrInst::ListGet { dst, list, idx } => {
                        let expected_ty = if is_float { IrType::Float } else { IrType::Int };
                        if func.vreg_types.get(dst.0 as usize) != Some(&expected_ty)
                            || !matches!(sym.get(&resolve(idx)), Some(DotSym::Iv))
                        {
                            continue 'lp;
                        }
                        let lr = resolve(list);
                        let src = if let Some(&DotSym::List(s)) = sym.get(&lr) {
                            s
                        } else if dom_pre(lr) {
                            ListSrc::VReg(lr)
                        } else {
                            continue 'lp;
                        };
                        sym.insert(dst, DotSym::Elem(src, false));
                    }
                    IrInst::ListGetOrDefault { dst, list, idx, .. } => {
                        let expected_ty = if is_float { IrType::Float } else { IrType::Int };
                        if func.vreg_types.get(dst.0 as usize) != Some(&expected_ty)
                            || !matches!(sym.get(&resolve(idx)), Some(DotSym::Iv))
                        {
                            continue 'lp;
                        }
                        let lr = resolve(list);
                        let src = if let Some(&DotSym::List(s)) = sym.get(&lr) {
                            s
                        } else if dom_pre(lr) {
                            ListSrc::VReg(lr)
                        } else {
                            continue 'lp;
                        };
                        sym.insert(dst, DotSym::Elem(src, true));
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        let ls = sym.get(&lr).copied().unwrap_or(DotSym::Other);
                        let rs = sym.get(&rr).copied().unwrap_or(DotSym::Other);
                        let flt = is_float_inst(&func.vreg_types, inst);
                        if !flt && op == IrBinOp::Add {
                            if (matches!(ls, DotSym::Iv) && const_ints.get(&rr) == Some(&1))
                                || (matches!(rs, DotSym::Iv) && const_ints.get(&lr) == Some(&1))
                            {
                                sym.insert(dst, DotSym::IvNext);
                                continue;
                            }
                        }
                        if flt != is_float {
                            continue 'lp;
                        }
                        match op {
                            IrBinOp::Mul => match (ls, rs) {
                                (DotSym::Elem(la, ga), DotSym::Elem(lb, gb)) => {
                                    sym.insert(dst, DotSym::Prod(la, lb, ga || gb));
                                }
                                _ => continue 'lp,
                            },
                            IrBinOp::Add => match (ls, rs) {
                                (DotSym::Acc, DotSym::Prod(la, lb, g))
                                | (DotSym::Prod(la, lb, g), DotSym::Acc) => {
                                    sym.insert(dst, DotSym::AccNext(la, lb, g));
                                }
                                _ => continue 'lp,
                            },
                            _ => continue 'lp,
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        let vr = resolve(val);
                        if slot == lp.iv_slot && matches!(sym.get(&vr), Some(DotSym::IvNext)) {
                            iv_ok = true;
                        } else if slot == acc_slot
                            && let Some(&DotSym::AccNext(la, lb, g)) = sym.get(&vr)
                        {
                            acc_res = Some((la, lb, g));
                        } else {
                            continue 'lp;
                        }
                    }
                    _ => continue 'lp,
                }
            }

            if iv_ok
                && let Some((lhs, rhs, needs_bounds_guard)) = acc_res
            {
                chosen = Some(DotPlan {
                    lp,
                    acc_slot,
                    lhs,
                    rhs,
                    is_float,
                    needs_bounds_guard,
                });
                break;
            }
        }

        let Some(plan) = chosen else {
            break;
        };
        seen_headers.insert(plan.lp.header_id);

        let lim_const = match plan.lp.limit {
            SimpleLoopLimit::Const(c) => Some(c),
            _ => None,
        };
        let mut pre_add = Vec::new();
        let lim_v = emit_simple_limit(func, &mut pre_add, plan.lp.limit);
        let lhs_v = match plan.lhs {
            ListSrc::VReg(v) => v,
            ListSrc::Slot(s) => {
                let v = fresh_vreg(func, IrType::Ptr);
                pre_add.push(IrInst::LoadSlot { dst: v, slot: s });
                v
            }
        };
        let rhs_v = match plan.rhs {
            ListSrc::VReg(v) => v,
            ListSrc::Slot(s) => {
                let v = fresh_vreg(func, IrType::Ptr);
                pre_add.push(IrInst::LoadSlot { dst: v, slot: s });
                v
            }
        };

        let emit_dot_body = |func: &mut IrFunction, out: &mut Vec<IrInst>| {
            let dot_ty = if plan.is_float {
                IrType::Float
            } else {
                IrType::Int
            };
            let dot_v = fresh_vreg(func, dot_ty);
            out.push(IrInst::ListDot {
                dst: dot_v,
                lhs: lhs_v,
                rhs: rhs_v,
                len: lim_v,
                is_float: plan.is_float,
                associative: false,
            });
            if plan.is_float {
                out.push(IrInst::StoreSlot {
                    slot: plan.acc_slot,
                    val: dot_v,
                });
            } else {
                let acc_old = fresh_vreg(func, IrType::Int);
                out.push(IrInst::LoadSlot {
                    dst: acc_old,
                    slot: plan.acc_slot,
                });
                let acc_new = fresh_vreg(func, IrType::Int);
                out.push(IrInst::BinOp {
                    dst: acc_new,
                    op: IrBinOp::Add,
                    lhs: acc_old,
                    rhs: dot_v,
                });
                out.push(IrInst::StoreSlot {
                    slot: plan.acc_slot,
                    val: acc_new,
                });
            }
            let iv_end = emit_max_zero_vreg(func, out, lim_v, lim_const);
            out.push(IrInst::StoreSlot {
                slot: plan.lp.iv_slot,
                val: iv_end,
            });
        };

        if !plan.needs_bounds_guard {
            emit_dot_body(func, &mut pre_add);
            func.blocks[plan.lp.preheader_idx].insts.extend(pre_add);
            func.blocks[plan.lp.preheader_idx].term = IrTerminator::Jump(plan.lp.exit_bb);
        } else {
            let fast_bb = next_block_id(func);
            let zero = fresh_vreg(func, IrType::Int);
            pre_add.push(IrInst::ConstInt {
                dst: zero,
                value: 0,
            });
            let ge0 = fresh_vreg(func, IrType::Bool);
            pre_add.push(IrInst::BinOp {
                dst: ge0,
                op: IrBinOp::Gte,
                lhs: lim_v,
                rhs: zero,
            });
            let len_a = fresh_vreg(func, IrType::Int);
            pre_add.push(IrInst::ListLen {
                dst: len_a,
                list: lhs_v,
            });
            let len_b = fresh_vreg(func, IrType::Int);
            pre_add.push(IrInst::ListLen {
                dst: len_b,
                list: rhs_v,
            });
            let ok_a = fresh_vreg(func, IrType::Bool);
            pre_add.push(IrInst::BinOp {
                dst: ok_a,
                op: IrBinOp::Gte,
                lhs: len_a,
                rhs: lim_v,
            });
            let ok_b = fresh_vreg(func, IrType::Bool);
            pre_add.push(IrInst::BinOp {
                dst: ok_b,
                op: IrBinOp::Gte,
                lhs: len_b,
                rhs: lim_v,
            });
            let t1 = fresh_vreg(func, IrType::Bool);
            pre_add.push(IrInst::BinOp {
                dst: t1,
                op: IrBinOp::And,
                lhs: ge0,
                rhs: ok_a,
            });
            let guard = fresh_vreg(func, IrType::Bool);
            pre_add.push(IrInst::BinOp {
                dst: guard,
                op: IrBinOp::And,
                lhs: t1,
                rhs: ok_b,
            });

            let mut fast_insts = Vec::new();
            emit_dot_body(func, &mut fast_insts);
            func.blocks[plan.lp.preheader_idx].insts.extend(pre_add);
            func.blocks[plan.lp.preheader_idx].term = IrTerminator::Branch {
                cond: guard,
                then_bb: fast_bb,
                else_bb: plan.lp.header_id,
            };
            func.blocks.push(IrBlock {
                id: fast_bb,
                label: "dot_fast".into(),
                insts: fast_insts,
                term: IrTerminator::Jump(plan.lp.exit_bb),
            });
        }
        report.vector_kernels_recognized += 1;
        remove_dead_code(func, report);
    }
}

/// Recognizes exact wrapping `i64` weighted multi-list accumulation loops
/// `for j = 0..lim { acc += sum_k w_k * list_k[j] + c }` into `IrInst::ListWeightedSum`.
fn recognize_list_weighted_sum(func: &mut IrFunction, report: &mut OptimizationReport) {
    let mut seen_headers: HashSet<BlockId> = HashSet::new();
    for _ in 0..8 {
        let loops = find_simple_counted_loops(func, &seen_headers);
        if loops.is_empty() {
            break;
        }
        let n = func.blocks.len();
        let indices = block_indices(func);
        let mut preds = vec![Vec::new(); n];
        for (i, blk) in func.blocks.iter().enumerate() {
            for succ in successors(&blk.term) {
                if let Some(&si) = indices.get(&succ) {
                    preds[si].push(i);
                }
            }
        }
        let dom = compute_dominators(func, &indices, &preds);

        let mut def_counts: HashMap<VReg, usize> = HashMap::new();
        let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
        let mut const_ints: HashMap<VReg, i64> = HashMap::new();
        let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
        for &p in &func.param_vregs {
            *def_counts.entry(p).or_insert(0) += 1;
            def_block.insert(p, None);
        }
        for (bi, blk) in func.blocks.iter().enumerate() {
            for inst in &blk.insts {
                if let Some(d) = inst.dst() {
                    *def_counts.entry(d).or_insert(0) += 1;
                    def_block.insert(d, Some(bi));
                }
                match *inst {
                    IrInst::ConstInt { dst, value } => {
                        const_ints.insert(dst, value);
                    }
                    IrInst::Copy { dst, src } => {
                        copy_src.insert(dst, src);
                    }
                    _ => {}
                }
            }
        }
        const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
        copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
        let resolve = |mut r: VReg| -> VReg {
            for _ in 0..16 {
                if let Some(&s) = copy_src.get(&r)
                    && s != r
                {
                    r = s;
                } else {
                    break;
                }
            }
            r
        };

        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        enum WListSrc {
            VReg(VReg),
            Slot(SlotId),
        }

        #[derive(Clone)]
        struct LinVal {
            has_acc: bool,
            terms: Vec<(WListSrc, i64)>,
            const_term: i64,
            needs_guard: bool,
        }

        impl LinVal {
            fn is_const(&self) -> Option<i64> {
                (!self.has_acc && self.terms.is_empty()).then_some(self.const_term)
            }
            fn add_terms(mut a: Vec<(WListSrc, i64)>, b: &[(WListSrc, i64)], sign: i64) -> Vec<(WListSrc, i64)> {
                for &(l, w) in b {
                    let sw = w.wrapping_mul(sign);
                    if let Some(entry) = a.iter_mut().find(|(el, _)| *el == l) {
                        entry.1 = entry.1.wrapping_add(sw);
                    } else {
                        a.push((l, sw));
                    }
                }
                a.retain(|(_, w)| *w != 0);
                a
            }
        }

        struct WeightedPlan {
            lp: SimpleCountedLoop,
            acc_slot: SlotId,
            terms: Vec<(WListSrc, i64)>,
            const_term: i64,
            needs_guard: bool,
        }

        let mut chosen: Option<WeightedPlan> = None;

        'lp: for lp in loops {
            let body = &func.blocks[lp.body_idx];
            if body.insts.is_empty() || body.insts.len() > 80 {
                continue;
            }
            let mut store_counts: HashMap<SlotId, usize> = HashMap::new();
            for inst in &body.insts {
                if let IrInst::StoreSlot { slot, .. } = *inst {
                    *store_counts.entry(slot).or_insert(0) += 1;
                }
            }
            if store_counts.len() != 2
                || store_counts.get(&lp.iv_slot) != Some(&1)
                || store_counts.values().any(|&c| c != 1)
            {
                continue;
            }
            let acc_slot = *store_counts.keys().find(|&&s| s != lp.iv_slot).unwrap();
            if func.slots.get(acc_slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
                continue;
            }

            let dom_pre = |r: VReg| -> bool {
                let rr = resolve(r);
                def_counts.get(&rr) == Some(&1)
                    && match def_block.get(&rr) {
                        Some(None) => true,
                        Some(Some(db)) => dom[lp.preheader_idx][*db],
                        None => false,
                    }
            };

            let mut iv_vregs: HashSet<VReg> = HashSet::new();
            let mut iv_next_vregs: HashSet<VReg> = HashSet::new();
            let mut list_slots: HashMap<VReg, WListSrc> = HashMap::new();
            let mut lin: HashMap<VReg, LinVal> = HashMap::new();
            let mut iv_ok = false;
            let mut acc_lin: Option<LinVal> = None;

            let lookup_lin = |r: VReg, lin: &HashMap<VReg, LinVal>| -> Option<LinVal> {
                let rr = resolve(r);
                if let Some(v) = lin.get(&rr) {
                    return Some(v.clone());
                }
                if let Some(&c) = const_ints.get(&rr)
                    && dom_pre(rr)
                {
                    return Some(LinVal {
                        has_acc: false,
                        terms: Vec::new(),
                        const_term: c,
                        needs_guard: false,
                    });
                }
                None
            };

            for inst in &body.insts {
                match *inst {
                    IrInst::Nop => {}
                    IrInst::ConstInt { dst, value } => {
                        lin.insert(
                            dst,
                            LinVal {
                                has_acc: false,
                                terms: Vec::new(),
                                const_term: value,
                                needs_guard: false,
                            },
                        );
                    }
                    IrInst::Copy { dst, src } => {
                        let sr = resolve(src);
                        if iv_vregs.contains(&sr) {
                            iv_vregs.insert(dst);
                        } else if iv_next_vregs.contains(&sr) {
                            iv_next_vregs.insert(dst);
                        } else if let Some(&ls) = list_slots.get(&sr) {
                            list_slots.insert(dst, ls);
                        } else if let Some(lv) = lookup_lin(sr, &lin) {
                            lin.insert(dst, lv);
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if slot == lp.iv_slot {
                            iv_vregs.insert(dst);
                        } else if slot == acc_slot {
                            lin.insert(
                                dst,
                                LinVal {
                                    has_acc: true,
                                    terms: Vec::new(),
                                    const_term: 0,
                                    needs_guard: false,
                                },
                            );
                        } else if func.slots.get(slot.0 as usize).map(|(_, t)| *t)
                            == Some(IrType::Ptr)
                        {
                            list_slots.insert(dst, WListSrc::Slot(slot));
                        } else {
                            continue 'lp;
                        }
                    }
                    IrInst::ListGet { dst, list, idx } => {
                        if func.vreg_types.get(dst.0 as usize) != Some(&IrType::Int)
                            || !iv_vregs.contains(&resolve(idx))
                        {
                            continue 'lp;
                        }
                        let lr = resolve(list);
                        let src = if let Some(&s) = list_slots.get(&lr) {
                            s
                        } else if dom_pre(lr) {
                            WListSrc::VReg(lr)
                        } else {
                            continue 'lp;
                        };
                        lin.insert(
                            dst,
                            LinVal {
                                has_acc: false,
                                terms: vec![(src, 1)],
                                const_term: 0,
                                needs_guard: false,
                            },
                        );
                    }
                    IrInst::ListGetOrDefault { dst, list, idx, .. } => {
                        if func.vreg_types.get(dst.0 as usize) != Some(&IrType::Int)
                            || !iv_vregs.contains(&resolve(idx))
                        {
                            continue 'lp;
                        }
                        let lr = resolve(list);
                        let src = if let Some(&s) = list_slots.get(&lr) {
                            s
                        } else if dom_pre(lr) {
                            WListSrc::VReg(lr)
                        } else {
                            continue 'lp;
                        };
                        lin.insert(
                            dst,
                            LinVal {
                                has_acc: false,
                                terms: vec![(src, 1)],
                                const_term: 0,
                                needs_guard: true,
                            },
                        );
                    }
                    IrInst::UnaryOp {
                        dst,
                        op: IrUnaryOp::Neg,
                        src,
                    } if !is_float_inst(&func.vreg_types, inst) => {
                        let Some(mut v) = lookup_lin(src, &lin) else {
                            continue 'lp;
                        };
                        if v.has_acc {
                            continue 'lp;
                        }
                        for (_, w) in &mut v.terms {
                            *w = w.wrapping_neg();
                        }
                        v.const_term = v.const_term.wrapping_neg();
                        lin.insert(dst, v);
                    }
                    IrInst::BinOp { dst, op, lhs, rhs }
                        if !is_float_inst(&func.vreg_types, inst) =>
                    {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        if op == IrBinOp::Add
                            && ((iv_vregs.contains(&lr) && const_ints.get(&rr) == Some(&1))
                                || (iv_vregs.contains(&rr) && const_ints.get(&lr) == Some(&1)))
                        {
                            iv_next_vregs.insert(dst);
                            continue;
                        }
                        let (Some(lv), Some(rv)) = (lookup_lin(lr, &lin), lookup_lin(rr, &lin))
                        else {
                            continue 'lp;
                        };
                        match op {
                            IrBinOp::Add => {
                                if lv.has_acc && rv.has_acc {
                                    continue 'lp;
                                }
                                lin.insert(
                                    dst,
                                    LinVal {
                                        has_acc: lv.has_acc || rv.has_acc,
                                        terms: LinVal::add_terms(lv.terms, &rv.terms, 1),
                                        const_term: lv.const_term.wrapping_add(rv.const_term),
                                        needs_guard: lv.needs_guard || rv.needs_guard,
                                    },
                                );
                            }
                            IrBinOp::Sub => {
                                if rv.has_acc {
                                    continue 'lp;
                                }
                                lin.insert(
                                    dst,
                                    LinVal {
                                        has_acc: lv.has_acc,
                                        terms: LinVal::add_terms(lv.terms, &rv.terms, -1),
                                        const_term: lv.const_term.wrapping_sub(rv.const_term),
                                        needs_guard: lv.needs_guard || rv.needs_guard,
                                    },
                                );
                            }
                            IrBinOp::Mul => {
                                let (factor, mut base) = if let Some(c) = lv.is_const() {
                                    if rv.has_acc {
                                        continue 'lp;
                                    }
                                    (c, rv)
                                } else if let Some(c) = rv.is_const() {
                                    if lv.has_acc {
                                        continue 'lp;
                                    }
                                    (c, lv)
                                } else {
                                    continue 'lp;
                                };
                                for (_, w) in &mut base.terms {
                                    *w = w.wrapping_mul(factor);
                                }
                                base.terms.retain(|(_, w)| *w != 0);
                                base.const_term = base.const_term.wrapping_mul(factor);
                                lin.insert(dst, base);
                            }
                            _ => continue 'lp,
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        let vr = resolve(val);
                        if slot == lp.iv_slot && iv_next_vregs.contains(&vr) {
                            iv_ok = true;
                        } else if slot == acc_slot
                            && let Some(lv) = lookup_lin(vr, &lin)
                            && lv.has_acc
                            && !lv.terms.is_empty()
                            && lv.terms.len() <= 8
                        {
                            acc_lin = Some(lv);
                        } else {
                            continue 'lp;
                        }
                    }
                    _ => continue 'lp,
                }
            }

            if iv_ok
                && let Some(lv) = acc_lin
            {
                chosen = Some(WeightedPlan {
                    lp,
                    acc_slot,
                    terms: lv.terms,
                    const_term: lv.const_term,
                    needs_guard: lv.needs_guard,
                });
                break;
            }
        }

        let Some(plan) = chosen else {
            break;
        };
        seen_headers.insert(plan.lp.header_id);

        let lim_const = match plan.lp.limit {
            SimpleLoopLimit::Const(c) => Some(c),
            _ => None,
        };
        let mut pre_add = Vec::new();
        let lim_v = emit_simple_limit(func, &mut pre_add, plan.lp.limit);
        let mut term_vregs: Vec<(VReg, i64)> = Vec::with_capacity(plan.terms.len());
        for &(src, w) in &plan.terms {
            let lv = match src {
                WListSrc::VReg(v) => v,
                WListSrc::Slot(s) => {
                    let v = fresh_vreg(func, IrType::Ptr);
                    pre_add.push(IrInst::LoadSlot { dst: v, slot: s });
                    v
                }
            };
            term_vregs.push((lv, w));
        }

        let emit_ws_body = |func: &mut IrFunction, out: &mut Vec<IrInst>| {
            let ws_v = fresh_vreg(func, IrType::Int);
            out.push(IrInst::ListWeightedSum {
                dst: ws_v,
                terms: term_vregs.clone(),
                len: lim_v,
            });
            let iv_end = emit_max_zero_vreg(func, out, lim_v, lim_const);
            let mut total_add = ws_v;
            if plan.const_term != 0 {
                let c_v = fresh_vreg(func, IrType::Int);
                out.push(IrInst::ConstInt {
                    dst: c_v,
                    value: plan.const_term,
                });
                let prod = fresh_vreg(func, IrType::Int);
                out.push(IrInst::BinOp {
                    dst: prod,
                    op: IrBinOp::Mul,
                    lhs: iv_end,
                    rhs: c_v,
                });
                let sum = fresh_vreg(func, IrType::Int);
                out.push(IrInst::BinOp {
                    dst: sum,
                    op: IrBinOp::Add,
                    lhs: ws_v,
                    rhs: prod,
                });
                total_add = sum;
            }
            let acc_old = fresh_vreg(func, IrType::Int);
            out.push(IrInst::LoadSlot {
                dst: acc_old,
                slot: plan.acc_slot,
            });
            let acc_new = fresh_vreg(func, IrType::Int);
            out.push(IrInst::BinOp {
                dst: acc_new,
                op: IrBinOp::Add,
                lhs: acc_old,
                rhs: total_add,
            });
            out.push(IrInst::StoreSlot {
                slot: plan.acc_slot,
                val: acc_new,
            });
            out.push(IrInst::StoreSlot {
                slot: plan.lp.iv_slot,
                val: iv_end,
            });
        };

        if !plan.needs_guard {
            emit_ws_body(func, &mut pre_add);
            func.blocks[plan.lp.preheader_idx].insts.extend(pre_add);
            func.blocks[plan.lp.preheader_idx].term = IrTerminator::Jump(plan.lp.exit_bb);
        } else {
            let fast_bb = next_block_id(func);
            let zero = fresh_vreg(func, IrType::Int);
            pre_add.push(IrInst::ConstInt {
                dst: zero,
                value: 0,
            });
            let mut guard = fresh_vreg(func, IrType::Bool);
            pre_add.push(IrInst::BinOp {
                dst: guard,
                op: IrBinOp::Gte,
                lhs: lim_v,
                rhs: zero,
            });
            for &(lv, _) in &term_vregs {
                let len_v = fresh_vreg(func, IrType::Int);
                pre_add.push(IrInst::ListLen {
                    dst: len_v,
                    list: lv,
                });
                let ok_l = fresh_vreg(func, IrType::Bool);
                pre_add.push(IrInst::BinOp {
                    dst: ok_l,
                    op: IrBinOp::Gte,
                    lhs: len_v,
                    rhs: lim_v,
                });
                let next_g = fresh_vreg(func, IrType::Bool);
                pre_add.push(IrInst::BinOp {
                    dst: next_g,
                    op: IrBinOp::And,
                    lhs: guard,
                    rhs: ok_l,
                });
                guard = next_g;
            }
            let mut fast_insts = Vec::new();
            emit_ws_body(func, &mut fast_insts);
            func.blocks[plan.lp.preheader_idx].insts.extend(pre_add);
            func.blocks[plan.lp.preheader_idx].term = IrTerminator::Branch {
                cond: guard,
                then_bb: fast_bb,
                else_bb: plan.lp.header_id,
            };
            func.blocks.push(IrBlock {
                id: fast_bb,
                label: "wsum_fast".into(),
                insts: fast_insts,
                term: IrTerminator::Jump(plan.lp.exit_bb),
            });
        }
        report.vector_kernels_recognized += 1;
        remove_dead_code(func, report);
    }
}

/// Translates a pure float loop body operating on `state_slots` (mapped to `state_regs`) and
/// optional invariant scalar inputs (`inv_map: VReg -> reg`) into `SimdFloatOp`s with simple
/// register recycling so `num_regs <= 14`.
fn lower_float_body_to_simd_ops(
    func: &IrFunction,
    insts: &[IrInst],
    state_slots: &[SlotId],
    state_regs: &[u8],
    iv_slot: SlotId,
    inv_map: &HashMap<VReg, u8>,
    const_floats: &HashMap<VReg, u64>,
    copy_src: &HashMap<VReg, VReg>,
    first_scratch_reg: u8,
) -> Option<(Vec<SimdFloatOp>, u8)> {
    const MAX_REGS: u8 = 14;
    let resolve = |mut r: VReg| -> VReg {
        for _ in 0..16 {
            if let Some(&s) = copy_src.get(&r)
                && s != r
            {
                r = s;
            } else {
                break;
            }
        }
        r
    };

    // Identify float comparison VRegs used only by Select in this block.
    let mut cmp_defs: HashMap<VReg, (u8, VReg, VReg)> = HashMap::new();
    let mut local_consts: HashMap<VReg, u64> = HashMap::new();
    let mut local_copies: HashMap<VReg, VReg> = HashMap::new();
    for inst in insts {
        match *inst {
            IrInst::ConstFloat { dst, bits } => {
                local_consts.insert(dst, bits);
            }
            IrInst::Copy { dst, src } => {
                local_copies.insert(dst, src);
            }
            IrInst::BinOp { dst, op, lhs, rhs }
                if is_float_inst(&func.vreg_types, inst)
                    && matches!(
                        op,
                        IrBinOp::Lt
                            | IrBinOp::Lte
                            | IrBinOp::Gt
                            | IrBinOp::Gte
                            | IrBinOp::Eq
                            | IrBinOp::Neq
                    ) =>
            {
                let code = match op {
                    IrBinOp::Lt => 0,
                    IrBinOp::Lte => 1,
                    IrBinOp::Gt => 2,
                    IrBinOp::Gte => 3,
                    IrBinOp::Eq => 4,
                    _ => 5,
                };
                cmp_defs.insert(dst, (code, lhs, rhs));
            }
            _ => {}
        }
    }

    // Track last use index for temporary float VRegs defined in `insts` to recycle scratch regs.
    let mut last_use: HashMap<VReg, usize> = HashMap::new();
    for (idx, inst) in insts.iter().enumerate() {
        for op in inst_operands_readonly(inst) {
            last_use.insert(op, idx);
            let r = local_copies.get(&op).copied().unwrap_or(op);
            last_use.insert(r, idx);
            if let Some(&(_, cl, cr)) = cmp_defs.get(&r) {
                last_use.insert(cl, idx);
                last_use.insert(cr, idx);
            }
        }
    }

    let mut scratch_free: Vec<u8> = (first_scratch_reg..MAX_REGS).rev().collect();
    let mut max_reg_used: u8 = first_scratch_reg.saturating_sub(1);
    let alloc_reg = |scratch_free: &mut Vec<u8>, max_reg_used: &mut u8| -> Option<u8> {
        let r = scratch_free.pop()?;
        if r > *max_reg_used {
            *max_reg_used = r;
        }
        Some(r)
    };

    let mut ops: Vec<SimdFloatOp> = Vec::new();
    let mut slot_cur: HashMap<SlotId, u8> = state_slots
        .iter()
        .copied()
        .zip(state_regs.iter().copied())
        .collect();
    let mut vreg_reg: HashMap<VReg, u8> = HashMap::new();
    // Owned scratch regs mapped to their defining VReg (so we can release after last_use if not held by a slot).
    let mut temp_owners: HashMap<u8, VReg> = HashMap::new();

    let get_float_reg = |r: VReg,
                             vreg_reg: &HashMap<VReg, u8>,
                             ops: &mut Vec<SimdFloatOp>,
                             scratch_free: &mut Vec<u8>,
                             max_reg_used: &mut u8|
     -> Option<(u8, bool)> {
        let r1 = local_copies.get(&r).copied().unwrap_or(r);
        let rr = resolve(r1);
        if let Some(&reg) = vreg_reg.get(&r).or_else(|| vreg_reg.get(&rr)) {
            return Some((reg, false));
        }
        if let Some(&reg) = inv_map.get(&rr) {
            return Some((reg, false));
        }
        if let Some(&bits) = local_consts.get(&r).or_else(|| const_floats.get(&rr)) {
            let reg = alloc_reg(scratch_free, max_reg_used)?;
            ops.push(SimdFloatOp::Const { dst: reg, bits });
            return Some((reg, true));
        }
        None
    };

    for (idx, inst) in insts.iter().enumerate() {
        // Release dead temporary scratch registers not currently referenced by any live slot.
        let held_by_slot: HashSet<u8> = slot_cur.values().copied().collect();
        let mut dead_regs: Vec<u8> = temp_owners
            .iter()
            .filter_map(|(&reg, &vr)| {
                let lu = last_use.get(&vr).copied().unwrap_or(0);
                if lu < idx && !held_by_slot.contains(&reg) {
                    Some(reg)
                } else {
                    None
                }
            })
            .collect();
        if !dead_regs.is_empty() {
            dead_regs.sort_unstable();
            for reg in dead_regs {
                temp_owners.remove(&reg);
                scratch_free.push(reg);
            }
            scratch_free.sort_unstable_by(|a, b| b.cmp(a));
        }

        match *inst {
            IrInst::Nop | IrInst::ConstInt { .. } | IrInst::ConstFloat { .. } => {}
            IrInst::Copy { dst, src } => {
                if func.vreg_types.get(dst.0 as usize) == Some(&IrType::Float) {
                    if let Some(&reg) = vreg_reg.get(&src) {
                        vreg_reg.insert(dst, reg);
                    }
                }
            }
            IrInst::LoadSlot { dst, slot } => {
                if slot == iv_slot {
                    continue;
                }
                let &reg = slot_cur.get(&slot)?;
                vreg_reg.insert(dst, reg);
            }
            IrInst::StoreSlot { slot, val } => {
                if slot == iv_slot {
                    continue;
                }
                if !slot_cur.contains_key(&slot) {
                    return None;
                }
                let (reg, ephemeral) = get_float_reg(
                    val,
                    &vreg_reg,
                    &mut ops,
                    &mut scratch_free,
                    &mut max_reg_used,
                )?;
                if ephemeral {
                    temp_owners.insert(reg, val);
                }
                slot_cur.insert(slot, reg);
            }
            IrInst::UnaryOp {
                dst,
                op: IrUnaryOp::Neg,
                src,
            } if is_float_inst(&func.vreg_types, inst) => {
                let (sreg, s_eph) = get_float_reg(
                    src,
                    &vreg_reg,
                    &mut ops,
                    &mut scratch_free,
                    &mut max_reg_used,
                )?;
                let dreg = alloc_reg(&mut scratch_free, &mut max_reg_used)?;
                ops.push(SimdFloatOp::Neg {
                    dst: dreg,
                    src: sreg,
                });
                if s_eph {
                    scratch_free.push(sreg);
                }
                vreg_reg.insert(dst, dreg);
                temp_owners.insert(dreg, dst);
            }
            IrInst::BinOp { dst, op, lhs, rhs } => {
                if !is_float_inst(&func.vreg_types, inst) {
                    // Only allow integer `iv + 1`.
                    if op == IrBinOp::Add {
                        continue;
                    }
                    return None;
                }
                if matches!(
                    op,
                    IrBinOp::Lt
                        | IrBinOp::Lte
                        | IrBinOp::Gt
                        | IrBinOp::Gte
                        | IrBinOp::Eq
                        | IrBinOp::Neq
                ) {
                    // Handled inline at `Select`.
                    continue;
                }
                let (lreg, l_eph) = get_float_reg(
                    lhs,
                    &vreg_reg,
                    &mut ops,
                    &mut scratch_free,
                    &mut max_reg_used,
                )?;
                let (rreg, r_eph) = get_float_reg(
                    rhs,
                    &vreg_reg,
                    &mut ops,
                    &mut scratch_free,
                    &mut max_reg_used,
                )?;
                let dreg = alloc_reg(&mut scratch_free, &mut max_reg_used)?;
                let simd_op = match op {
                    IrBinOp::Add => SimdFloatOp::Add {
                        dst: dreg,
                        lhs: lreg,
                        rhs: rreg,
                    },
                    IrBinOp::Sub => SimdFloatOp::Sub {
                        dst: dreg,
                        lhs: lreg,
                        rhs: rreg,
                    },
                    IrBinOp::Mul => SimdFloatOp::Mul {
                        dst: dreg,
                        lhs: lreg,
                        rhs: rreg,
                    },
                    IrBinOp::Div => SimdFloatOp::Div {
                        dst: dreg,
                        lhs: lreg,
                        rhs: rreg,
                    },
                    _ => return None,
                };
                ops.push(simd_op);
                if l_eph {
                    scratch_free.push(lreg);
                }
                if r_eph {
                    scratch_free.push(rreg);
                }
                vreg_reg.insert(dst, dreg);
                temp_owners.insert(dreg, dst);
            }
            IrInst::Select {
                dst,
                cond,
                then_val,
                else_val,
            } if func.vreg_types.get(dst.0 as usize) == Some(&IrType::Float) => {
                let cr = local_copies.get(&cond).copied().unwrap_or(cond);
                let &(cmp_code, cl, crhs) = cmp_defs.get(&cr)?;
                let (lreg, l_eph) = get_float_reg(
                    cl,
                    &vreg_reg,
                    &mut ops,
                    &mut scratch_free,
                    &mut max_reg_used,
                )?;
                let (rreg, r_eph) = get_float_reg(
                    crhs,
                    &vreg_reg,
                    &mut ops,
                    &mut scratch_free,
                    &mut max_reg_used,
                )?;
                let (treg, t_eph) = get_float_reg(
                    then_val,
                    &vreg_reg,
                    &mut ops,
                    &mut scratch_free,
                    &mut max_reg_used,
                )?;
                let (ereg, e_eph) = get_float_reg(
                    else_val,
                    &vreg_reg,
                    &mut ops,
                    &mut scratch_free,
                    &mut max_reg_used,
                )?;
                let dreg = alloc_reg(&mut scratch_free, &mut max_reg_used)?;
                ops.push(SimdFloatOp::SelectCmp {
                    dst: dreg,
                    cmp: cmp_code,
                    lhs: lreg,
                    rhs: rreg,
                    then_v: treg,
                    else_v: ereg,
                });
                if l_eph {
                    scratch_free.push(lreg);
                }
                if r_eph {
                    scratch_free.push(rreg);
                }
                if t_eph {
                    scratch_free.push(treg);
                }
                if e_eph {
                    scratch_free.push(ereg);
                }
                vreg_reg.insert(dst, dreg);
                temp_owners.insert(dreg, dst);
            }
            _ => return None,
        }
    }

    // Write final slot values back to their canonical `state_regs` (parallel-copy safe).
    let state_set: HashSet<u8> = state_regs.iter().copied().collect();
    let mut staging: Vec<(u8, u8)> = Vec::new();
    for (&slot, &dst_reg) in state_slots.iter().zip(state_regs.iter()) {
        let cur = slot_cur[&slot];
        if cur != dst_reg {
            if state_set.contains(&cur) {
                let tmp = alloc_reg(&mut scratch_free, &mut max_reg_used)?;
                ops.push(SimdFloatOp::Copy { dst: tmp, src: cur });
                staging.push((dst_reg, tmp));
            } else {
                staging.push((dst_reg, cur));
            }
        }
    }
    for (dst_reg, src_reg) in staging {
        ops.push(SimdFloatOp::Copy {
            dst: dst_reg,
            src: src_reg,
        });
    }

    let num_regs = (max_reg_used + 1).max(first_scratch_reg);
    if num_regs > MAX_REGS {
        return None;
    }
    Some((ops, num_regs))
}

/// Form 1 of `SimdFloatBatch`: outer loop over `chains` independent inner pure-float loops
/// summed into `total = +0.0` (supports exact precomputed outer float seed recurrences for
/// constant `2 <= chains <= 10`, e.g., `wc8_8chain_float`).
fn recognize_simd_float_batch_nested(func: &mut IrFunction, report: &mut OptimizationReport) {
    for _ in 0..4 {
        let n = func.blocks.len();
        if n < 6 {
            break;
        }
        let indices = block_indices(func);
        let Some(&entry_idx) = indices.get(&BlockId(0)) else {
            break;
        };
        let mut preds = vec![Vec::new(); n];
        for (i, blk) in func.blocks.iter().enumerate() {
            for succ in successors(&blk.term) {
                if let Some(&si) = indices.get(&succ) {
                    preds[si].push(i);
                }
            }
        }
        let dom = compute_dominators(func, &indices, &preds);

        let mut def_counts: HashMap<VReg, usize> = HashMap::new();
        let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
        let mut const_ints: HashMap<VReg, i64> = HashMap::new();
        let mut const_floats: HashMap<VReg, u64> = HashMap::new();
        let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
        for &p in &func.param_vregs {
            *def_counts.entry(p).or_insert(0) += 1;
            def_block.insert(p, None);
        }
        for (bi, blk) in func.blocks.iter().enumerate() {
            for inst in &blk.insts {
                if let Some(d) = inst.dst() {
                    *def_counts.entry(d).or_insert(0) += 1;
                    def_block.insert(d, Some(bi));
                }
                match *inst {
                    IrInst::ConstInt { dst, value } => {
                        const_ints.insert(dst, value);
                    }
                    IrInst::ConstFloat { dst, bits } => {
                        const_floats.insert(dst, bits);
                    }
                    IrInst::Copy { dst, src } => {
                        copy_src.insert(dst, src);
                    }
                    _ => {}
                }
            }
        }
        const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
        const_floats.retain(|r, _| def_counts.get(r) == Some(&1));
        copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
        let resolve = |mut r: VReg| -> VReg {
            for _ in 0..16 {
                if let Some(&s) = copy_src.get(&r)
                    && s != r
                {
                    r = s;
                } else {
                    break;
                }
            }
            r
        };

        let parse_hdr = |h_idx: usize, pre_idx: usize| -> Option<(SlotId, SimpleLoopLimit, usize, BlockId)> {
            let h = &func.blocks[h_idx];
            let IrTerminator::Branch {
                cond,
                then_bb,
                else_bb,
            } = h.term
            else {
                return None;
            };
            let &then_idx = indices.get(&then_bb)?;
            let mut h_loads: HashMap<VReg, SlotId> = HashMap::new();
            let mut h_consts: HashMap<VReg, i64> = HashMap::new();
            let mut cmp: Option<(VReg, VReg)> = None;
            for inst in &h.insts {
                match *inst {
                    IrInst::Nop | IrInst::Copy { .. } => {}
                    IrInst::LoadSlot { dst, slot } => {
                        h_loads.insert(dst, slot);
                    }
                    IrInst::ConstInt { dst, value } => {
                        h_consts.insert(dst, value);
                    }
                    IrInst::BinOp {
                        dst,
                        op: IrBinOp::Lt,
                        lhs,
                        rhs,
                    } if dst == cond && !is_float_inst(&func.vreg_types, inst) => {
                        cmp = Some((lhs, rhs));
                    }
                    _ => return None,
                }
            }
            let (l, r) = cmp?;
            let lr = resolve(l);
            let rr = resolve(r);
            let &slot = h_loads.get(&lr)?;
            if func.slots.get(slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
                return None;
            }
            let lim = if let Some(&c) = h_consts.get(&rr).or_else(|| const_ints.get(&rr)) {
                SimpleLoopLimit::Const(c)
            } else if def_counts.get(&rr) == Some(&1)
                && match def_block.get(&rr) {
                    Some(None) => true,
                    Some(Some(db)) => dom[pre_idx][*db],
                    None => false,
                }
                && !is_float_vreg(&func.vreg_types, rr)
            {
                SimpleLoopLimit::VReg(rr)
            } else {
                return None;
            };
            Some((slot, lim, then_idx, else_bb))
        };

        #[derive(Clone, Copy)]
        enum SeedStepOp {
            Add(u64),
            Sub(u64),
            Mul(u64),
        }

        struct BatchNestedPlan {
            outer_pre_idx: usize,
            outer_exit_bb: BlockId,
            c_slot: SlotId,
            total_slot: SlotId,
            seed_recurrence: Option<(SlotId, SeedStepOp, usize)>,
            chains: SimpleLoopLimit,
            steps: SimpleLoopLimit,
            body_inv_inputs: Vec<VReg>,
            init_const_map: Vec<(usize, u64)>, // (state_idx, const_bits)
            init_seed_states: Vec<usize>,      // state indices initialized from seed_slot
            body_ops: Vec<SimdFloatOp>,
            result_reg: u8,
            num_regs: u8,
            state_regs: Vec<u8>,
        }

        let mut chosen: Option<BatchNestedPlan> = None;

        'outer: for outer_head_idx in 0..n {
            let outer_head_id = func.blocks[outer_head_idx].id;
            if outer_head_id == BlockId(0) || preds[outer_head_idx].len() != 2 {
                continue;
            }
            let (p0, p1) = (preds[outer_head_idx][0], preds[outer_head_idx][1]);
            let (outer_pre_idx, inner_exit_idx) =
                if dom[p1][outer_head_idx] && !dom[p0][outer_head_idx] {
                    (p0, p1)
                } else if dom[p0][outer_head_idx] && !dom[p1][outer_head_idx] {
                    (p1, p0)
                } else {
                    continue;
                };
            if func.blocks[outer_pre_idx].term != IrTerminator::Jump(outer_head_id)
                || func.blocks[inner_exit_idx].term != IrTerminator::Jump(outer_head_id)
                || !dom[outer_pre_idx][entry_idx]
            {
                continue;
            }
            let Some((c_slot, chains_lim, outer_body_idx, outer_exit_bb)) =
                parse_hdr(outer_head_idx, outer_pre_idx)
            else {
                continue;
            };
            if preds[outer_body_idx] != vec![outer_head_idx] {
                continue;
            }
            let IrTerminator::Jump(inner_head_id) = func.blocks[outer_body_idx].term else {
                continue;
            };
            let Some(&inner_head_idx) = indices.get(&inner_head_id) else {
                continue;
            };
            if preds[inner_head_idx].len() != 2 {
                continue;
            }
            let inner_body_idx = if preds[inner_head_idx][0] == outer_body_idx {
                preds[inner_head_idx][1]
            } else if preds[inner_head_idx][1] == outer_body_idx {
                preds[inner_head_idx][0]
            } else {
                continue;
            };
            if func.blocks[inner_body_idx].term != IrTerminator::Jump(inner_head_id)
                || preds[inner_body_idx] != vec![inner_head_idx]
            {
                continue;
            }
            let Some((i_slot, steps_lim, inner_then_idx, inner_exit_bb)) =
                parse_hdr(inner_head_idx, outer_pre_idx)
            else {
                continue;
            };
            if inner_then_idx != inner_body_idx
                || indices.get(&inner_exit_bb) != Some(&inner_exit_idx)
                || preds[inner_exit_idx] != vec![inner_head_idx]
                || i_slot == c_slot
            {
                continue;
            }

            let nest_blocks: HashSet<usize> = HashSet::from([
                outer_head_idx,
                outer_body_idx,
                inner_head_idx,
                inner_body_idx,
                inner_exit_idx,
            ]);
            if nest_blocks.len() != 5 {
                continue;
            }
            let Some(c_init) = find_slot_init_before(func, &preds, &dom, c_slot, outer_pre_idx)
            else {
                continue;
            };
            if const_ints.get(&resolve(c_init)) != Some(&0) {
                continue;
            }

            // Parse `inner_exit`: must update `total_slot = total_slot + res_slot`, `c_slot = c_slot + 1`,
            // and optionally one outer float recurrence `seed_slot = seed_slot op const`.
            let mut ie_loads: HashMap<VReg, SlotId> = HashMap::new();
            let mut ie_c_inc: HashSet<VReg> = HashSet::new();
            let mut ie_float_add: HashMap<VReg, (SlotId, SlotId)> = HashMap::new();
            let mut ie_seed_step: HashMap<VReg, (SlotId, SeedStepOp)> = HashMap::new();
            let mut ie_consts: HashMap<VReg, u64> = HashMap::new();
            let mut total_slot_opt: Option<SlotId> = None;
            let mut res_slot_opt: Option<SlotId> = None;
            let mut seed_rec: Option<(SlotId, SeedStepOp)> = None;
            let mut c_stored = false;
            for inst in &func.blocks[inner_exit_idx].insts {
                match *inst {
                    IrInst::Nop | IrInst::ConstInt { .. } | IrInst::Copy { .. } => {}
                    IrInst::ConstFloat { dst, bits } => {
                        ie_consts.insert(dst, bits);
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        ie_loads.insert(dst, slot);
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        if !is_float_inst(&func.vreg_types, inst) {
                            if op == IrBinOp::Add
                                && ((ie_loads.get(&lr) == Some(&c_slot)
                                    && const_ints.get(&rr) == Some(&1))
                                    || (ie_loads.get(&rr) == Some(&c_slot)
                                        && const_ints.get(&lr) == Some(&1)))
                            {
                                ie_c_inc.insert(dst);
                            } else {
                                continue 'outer;
                            }
                        } else {
                            let lc = ie_consts.get(&lr).or_else(|| const_floats.get(&lr)).copied();
                            let rc = ie_consts.get(&rr).or_else(|| const_floats.get(&rr)).copied();
                            if op == IrBinOp::Add
                                && let (Some(&sa), Some(&sb)) =
                                    (ie_loads.get(&lr), ie_loads.get(&rr))
                            {
                                ie_float_add.insert(dst, (sa, sb));
                            } else if let (Some(&s), Some(c)) = (ie_loads.get(&lr), rc) {
                                let step = match op {
                                    IrBinOp::Add => SeedStepOp::Add(c),
                                    IrBinOp::Sub => SeedStepOp::Sub(c),
                                    IrBinOp::Mul => SeedStepOp::Mul(c),
                                    _ => continue 'outer,
                                };
                                ie_seed_step.insert(dst, (s, step));
                            } else if let (Some(c), Some(&s)) = (lc, ie_loads.get(&rr)) {
                                let step = match op {
                                    IrBinOp::Add => SeedStepOp::Add(c),
                                    IrBinOp::Mul => SeedStepOp::Mul(c),
                                    _ => continue 'outer,
                                };
                                ie_seed_step.insert(dst, (s, step));
                            } else {
                                continue 'outer;
                            }
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        let vr = resolve(val);
                        if slot == c_slot && !c_stored && ie_c_inc.contains(&vr) {
                            c_stored = true;
                        } else if total_slot_opt.is_none()
                            && func.slots.get(slot.0 as usize).map(|(_, t)| *t)
                                == Some(IrType::Float)
                            && let Some(&(sa, sb)) = ie_float_add.get(&vr)
                        {
                            if sa == slot && sb != slot {
                                total_slot_opt = Some(slot);
                                res_slot_opt = Some(sb);
                            } else if sb == slot && sa != slot {
                                total_slot_opt = Some(slot);
                                res_slot_opt = Some(sa);
                            } else {
                                continue 'outer;
                            }
                        } else if seed_rec.is_none()
                            && func.slots.get(slot.0 as usize).map(|(_, t)| *t)
                                == Some(IrType::Float)
                            && let Some(&(ss, sop)) = ie_seed_step.get(&vr)
                            && ss == slot
                        {
                            seed_rec = Some((slot, sop));
                        } else {
                            continue 'outer;
                        }
                    }
                    _ => continue 'outer,
                }
            }
            let (Some(total_slot), Some(res_slot)) = (total_slot_opt, res_slot_opt) else {
                continue;
            };
            if !c_stored || res_slot == total_slot {
                continue;
            }
            let Some(tot_init) =
                find_slot_init_before(func, &preds, &dom, total_slot, outer_pre_idx)
            else {
                continue;
            };
            if const_floats.get(&resolve(tot_init)) != Some(&0u64) {
                continue;
            }

            // If there's an outer float seed recurrence, require constant `2 <= chains <= 10`.
            let seed_recurrence = if let Some((ss, sop)) = seed_rec {
                let SimpleLoopLimit::Const(k) = chains_lim else {
                    continue;
                };
                if !(2..=10).contains(&k) {
                    continue;
                }
                Some((ss, sop, k as usize))
            } else {
                None
            };

            // Inspect `inner_body`: collect inner float state slots + verify `i_slot = i + 1`.
            let inner_body = &func.blocks[inner_body_idx];
            if inner_body.insts.is_empty() || inner_body.insts.len() > 64 {
                continue;
            }
            let mut inner_stores: Vec<SlotId> = Vec::new();
            let mut iv_inc_ok = false;
            let mut ib_loads: HashMap<VReg, SlotId> = HashMap::new();
            let mut ib_iv_next: HashSet<VReg> = HashSet::new();
            for inst in &inner_body.insts {
                match *inst {
                    IrInst::LoadSlot { dst, slot } => {
                        ib_loads.insert(dst, slot);
                    }
                    IrInst::BinOp {
                        dst,
                        op: IrBinOp::Add,
                        lhs,
                        rhs,
                    } if !is_float_inst(&func.vreg_types, inst) => {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        if (ib_loads.get(&lr) == Some(&i_slot) && const_ints.get(&rr) == Some(&1))
                            || (ib_loads.get(&rr) == Some(&i_slot)
                                && const_ints.get(&lr) == Some(&1))
                        {
                            ib_iv_next.insert(dst);
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        if slot == i_slot {
                            if iv_inc_ok || !ib_iv_next.contains(&resolve(val)) {
                                continue 'outer;
                            }
                            iv_inc_ok = true;
                        } else {
                            if func.slots.get(slot.0 as usize).map(|(_, t)| *t)
                                != Some(IrType::Float)
                                || inner_stores.contains(&slot)
                                || slot == total_slot
                                || seed_recurrence.is_some_and(|(ss, _, _)| ss == slot)
                            {
                                continue 'outer;
                            }
                            inner_stores.push(slot);
                        }
                    }
                    _ => {}
                }
            }
            if !iv_inc_ok || inner_stores.is_empty() || inner_stores.len() > 6 {
                continue;
            }
            let Some(res_state_idx) = inner_stores.iter().position(|&s| s == res_slot) else {
                continue;
            };

            // Verify all inner state slots + `i_slot` are dead outside the outer loop.
            let inner_dead_out = !func.blocks.iter().enumerate().any(|(bi, blk)| {
                if nest_blocks.contains(&bi) {
                    return false;
                }
                blk.insts.iter().any(|inst| {
                    matches!(
                        *inst,
                        IrInst::LoadSlot { slot, .. }
                            if slot == i_slot || inner_stores.contains(&slot)
                    )
                })
            });
            if !inner_dead_out {
                continue;
            }

            // Inspect `outer_body`: initializes `i_slot = 0` and each inner state slot to either a
            // float constant or `LoadSlot(seed_slot)`.
            let mut ob_loads: HashMap<VReg, SlotId> = HashMap::new();
            let mut ob_consts: HashMap<VReg, u64> = HashMap::new();
            let mut i_init_ok = false;
            let mut init_const_map: Vec<(usize, u64)> = Vec::new();
            let mut init_seed_states: Vec<usize> = Vec::new();
            let mut inited_states: HashSet<usize> = HashSet::new();
            for inst in &func.blocks[outer_body_idx].insts {
                match *inst {
                    IrInst::Nop | IrInst::ConstInt { .. } | IrInst::Copy { .. } => {}
                    IrInst::ConstFloat { dst, bits } => {
                        ob_consts.insert(dst, bits);
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        ob_loads.insert(dst, slot);
                    }
                    IrInst::StoreSlot { slot, val } => {
                        let vr = resolve(val);
                        if slot == i_slot && !i_init_ok && const_ints.get(&vr) == Some(&0) {
                            i_init_ok = true;
                        } else if let Some(sidx) = inner_stores.iter().position(|&s| s == slot)
                            && inited_states.insert(sidx)
                        {
                            if let Some(&bits) =
                                ob_consts.get(&vr).or_else(|| const_floats.get(&vr))
                            {
                                init_const_map.push((sidx, bits));
                            } else if let Some((ss, _, _)) = seed_recurrence
                                && ob_loads.get(&vr) == Some(&ss)
                            {
                                init_seed_states.push(sidx);
                            } else {
                                continue 'outer;
                            }
                        } else {
                            continue 'outer;
                        }
                    }
                    _ => continue 'outer,
                }
            }
            if !i_init_ok || inited_states.len() != inner_stores.len() {
                continue;
            }

            // Collect outer-invariant non-constant Float VRegs used in `inner_body`.
            let inner_defs: HashSet<VReg> =
                inner_body.insts.iter().filter_map(IrInst::dst).collect();
            let mut body_inv_inputs: Vec<VReg> = Vec::new();
            for inst in &inner_body.insts {
                for op in inst_operands_readonly(inst) {
                    let r = resolve(op);
                    if !inner_defs.contains(&r)
                        && !const_floats.contains_key(&r)
                        && func.vreg_types.get(r.0 as usize) == Some(&IrType::Float)
                        && def_counts.get(&r) == Some(&1)
                        && match def_block.get(&r) {
                            Some(None) => true,
                            Some(Some(db)) => dom[outer_pre_idx][*db],
                            None => false,
                        }
                        && !body_inv_inputs.contains(&r)
                    {
                        body_inv_inputs.push(r);
                    }
                }
            }

            // Register layout:
            // reg 0: lane index `c`
            // regs 1..1+B: `body_inv_inputs` (preserved throughout body)
            // During init_ops: regs (1+B)..(1+B+K) hold `seed_0..seed_{K-1}` (if seed_recurrence)
            // After init_ops: regs (1+B)..(1+B+M) hold `inner_stores[0..M]`, scratch starts at `1+B+M`.
            let b_cnt = body_inv_inputs.len();
            let k_cnt = seed_recurrence.map(|(_, _, k)| k).unwrap_or(0);
            let m_cnt = inner_stores.len();
            // Need enough registers for init_ops (`1 + b_cnt + k_cnt + 2 <= 14`) when seed_recurrence exists.
            if k_cnt > 0 && 1 + b_cnt + k_cnt + 2 > 14 {
                continue;
            }
            if 1 + b_cnt + m_cnt + 2 > 14 {
                continue;
            }
            let inv_map: HashMap<VReg, u8> = body_inv_inputs
                .iter()
                .enumerate()
                .map(|(i, &r)| (r, (1 + i) as u8))
                .collect();
            let state_regs: Vec<u8> = (0..m_cnt).map(|i| (1 + b_cnt + i) as u8).collect();
            let first_scratch = (1 + b_cnt + m_cnt) as u8;
            let Some((body_ops, body_num_regs)) = lower_float_body_to_simd_ops(
                func,
                &inner_body.insts,
                &inner_stores,
                &state_regs,
                i_slot,
                &inv_map,
                &const_floats,
                &copy_src,
                first_scratch,
            ) else {
                continue;
            };
            let init_num_regs = if k_cnt > 0 {
                (1 + b_cnt + k_cnt + 2) as u8
            } else {
                (1 + b_cnt + m_cnt) as u8
            };
            let num_regs = body_num_regs.max(init_num_regs);
            if num_regs > 14 {
                continue;
            }

            chosen = Some(BatchNestedPlan {
                outer_pre_idx,
                outer_exit_bb,
                c_slot,
                total_slot,
                seed_recurrence,
                chains: chains_lim,
                steps: steps_lim,
                body_inv_inputs,
                init_const_map,
                init_seed_states,
                body_ops,
                result_reg: state_regs[res_state_idx],
                num_regs,
                state_regs,
            });
            break;
        }

        let Some(plan) = chosen else {
            break;
        };

        let mut pre_add = Vec::new();
        let chains_v = emit_simple_limit(func, &mut pre_add, plan.chains);
        let steps_v = emit_simple_limit(func, &mut pre_add, plan.steps);
        let mut inputs = plan.body_inv_inputs.clone();
        let b_cnt = plan.body_inv_inputs.len();
        let mut init_ops: Vec<SimdFloatOp> = Vec::new();
        let mut final_seed_v: Option<(SlotId, VReg)> = None;

        if let Some((seed_slot, step_op, k_cnt)) = plan.seed_recurrence {
            // Unroll exact sequential IEEE-754 seed recurrence in `outer_preheader`.
            let mut cur_s = fresh_vreg(func, IrType::Float);
            pre_add.push(IrInst::LoadSlot {
                dst: cur_s,
                slot: seed_slot,
            });
            inputs.push(cur_s);
            let (ir_op, c_bits) = match step_op {
                SeedStepOp::Add(b) => (IrBinOp::Add, b),
                SeedStepOp::Sub(b) => (IrBinOp::Sub, b),
                SeedStepOp::Mul(b) => (IrBinOp::Mul, b),
            };
            let c_v = fresh_vreg(func, IrType::Float);
            pre_add.push(IrInst::ConstFloat {
                dst: c_v,
                bits: c_bits,
            });
            for step_i in 0..k_cnt {
                let nxt = fresh_vreg(func, IrType::Float);
                pre_add.push(IrInst::BinOp {
                    dst: nxt,
                    op: ir_op,
                    lhs: cur_s,
                    rhs: c_v,
                });
                cur_s = nxt;
                if step_i + 1 < k_cnt {
                    inputs.push(cur_s);
                }
            }
            final_seed_v = Some((seed_slot, cur_s));

            // Select `seed[c]` into `sel_reg = 1 + b_cnt + k_cnt` using `k_reg = sel_reg + 1`.
            let base_seed_reg = (1 + b_cnt) as u8;
            let sel_reg = (1 + b_cnt + k_cnt) as u8;
            let k_reg = sel_reg + 1;
            init_ops.push(SimdFloatOp::Copy {
                dst: sel_reg,
                src: base_seed_reg,
            });
            for k in 1..k_cnt {
                init_ops.push(SimdFloatOp::Const {
                    dst: k_reg,
                    bits: (k as f64).to_bits(),
                });
                init_ops.push(SimdFloatOp::SelectCmp {
                    dst: sel_reg,
                    cmp: 4, // Eq
                    lhs: 0,
                    rhs: k_reg,
                    then_v: base_seed_reg + (k as u8),
                    else_v: sel_reg,
                });
            }
            // Now assign all state registers (seed-initialized states copy from `sel_reg`,
            // const-initialized states load their constant).
            for &sidx in &plan.init_seed_states {
                init_ops.push(SimdFloatOp::Copy {
                    dst: plan.state_regs[sidx],
                    src: sel_reg,
                });
            }
            for &(sidx, bits) in &plan.init_const_map {
                init_ops.push(SimdFloatOp::Const {
                    dst: plan.state_regs[sidx],
                    bits,
                });
            }
        } else {
            for &(sidx, bits) in &plan.init_const_map {
                init_ops.push(SimdFloatOp::Const {
                    dst: plan.state_regs[sidx],
                    bits,
                });
            }
        }

        let res_v = fresh_vreg(func, IrType::Float);
        pre_add.push(IrInst::SimdFloatBatch {
            dst: res_v,
            chains: chains_v,
            steps: steps_v,
            inputs,
            num_regs: plan.num_regs,
            init_ops,
            body_ops: plan.body_ops,
            result_reg: plan.result_reg,
        });
        pre_add.push(IrInst::StoreSlot {
            slot: plan.total_slot,
            val: res_v,
        });
        let c_const = match plan.chains {
            SimpleLoopLimit::Const(c) => Some(c),
            _ => None,
        };
        let c_end = emit_max_zero_vreg(func, &mut pre_add, chains_v, c_const);
        pre_add.push(IrInst::StoreSlot {
            slot: plan.c_slot,
            val: c_end,
        });
        if let Some((ss, sv)) = final_seed_v {
            pre_add.push(IrInst::StoreSlot { slot: ss, val: sv });
        }

        func.blocks[plan.outer_pre_idx].insts.extend(pre_add);
        func.blocks[plan.outer_pre_idx].term = IrTerminator::Jump(plan.outer_exit_bb);
        report.vector_kernels_recognized += 1;
        remove_dead_code(func, report);
    }
}

/// Form 2 of `SimdFloatBatch` (SLP): single counted loop updating `2..=8` independent isomorphic
/// pure-float chains whose only post-loop use is their left-to-right sum in `exit_bb`.
fn recognize_simd_float_batch_slp(func: &mut IrFunction, report: &mut OptimizationReport) {
    let seen_headers: HashSet<BlockId> = HashSet::new();
    for _ in 0..4 {
        let loops = find_simple_counted_loops(func, &seen_headers);
        if loops.is_empty() {
            break;
        }
        let n = func.blocks.len();
        let indices = block_indices(func);
        let mut preds = vec![Vec::new(); n];
        for (i, blk) in func.blocks.iter().enumerate() {
            for succ in successors(&blk.term) {
                if let Some(&si) = indices.get(&succ) {
                    preds[si].push(i);
                }
            }
        }
        let dom = compute_dominators(func, &indices, &preds);

        let mut def_counts: HashMap<VReg, usize> = HashMap::new();
        let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
        let mut const_ints: HashMap<VReg, i64> = HashMap::new();
        let mut const_floats: HashMap<VReg, u64> = HashMap::new();
        let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
        for &p in &func.param_vregs {
            *def_counts.entry(p).or_insert(0) += 1;
            def_block.insert(p, None);
        }
        for (bi, blk) in func.blocks.iter().enumerate() {
            for inst in &blk.insts {
                if let Some(d) = inst.dst() {
                    *def_counts.entry(d).or_insert(0) += 1;
                    def_block.insert(d, Some(bi));
                }
                match *inst {
                    IrInst::ConstInt { dst, value } => {
                        const_ints.insert(dst, value);
                    }
                    IrInst::ConstFloat { dst, bits } => {
                        const_floats.insert(dst, bits);
                    }
                    IrInst::Copy { dst, src } => {
                        copy_src.insert(dst, src);
                    }
                    _ => {}
                }
            }
        }
        const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
        const_floats.retain(|r, _| def_counts.get(r) == Some(&1));
        copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
        let resolve = |mut r: VReg| -> VReg {
            for _ in 0..16 {
                if let Some(&s) = copy_src.get(&r)
                    && s != r
                {
                    r = s;
                } else {
                    break;
                }
            }
            r
        };

        struct SlpPlan {
            lp: SimpleCountedLoop,
            exit_idx: usize,
            sum_dst: VReg,
            sum_inst_indices: HashSet<usize>,
            lanes: Vec<Vec<SlotId>>, // M lanes, each of size A (1 or 2)
            body_inv_inputs: Vec<VReg>,
            body_ops: Vec<SimdFloatOp>,
            result_reg: u8,
            state_regs: Vec<u8>,
            init_per_slot: Vec<Result<u64, Vec<VReg>>>, // Ok(shared_const_bits) or Err(M VRegs)
            num_regs: u8,
        }

        let mut chosen: Option<SlpPlan> = None;

        'lp: for lp in loops {
            let Some(&exit_idx) = indices.get(&lp.exit_bb) else {
                continue;
            };
            if preds[exit_idx] != vec![lp.header_idx] {
                continue;
            }
            let body = &func.blocks[lp.body_idx];
            if body.insts.is_empty() || body.insts.len() > 256 {
                continue;
            }

            // Collect stored slots: 1 `iv_slot` + float slots (each stored once).
            let mut float_slots: Vec<SlotId> = Vec::new();
            let mut iv_stored = false;
            let mut b_loads: HashMap<VReg, SlotId> = HashMap::new();
            let mut b_iv_next: HashSet<VReg> = HashSet::new();
            let mut vreg_deps: HashMap<VReg, HashSet<SlotId>> = HashMap::new();
            let mut slot_deps: HashMap<SlotId, HashSet<SlotId>> = HashMap::new();

            for inst in &body.insts {
                match *inst {
                    IrInst::Nop | IrInst::ConstInt { .. } | IrInst::ConstFloat { .. } => {}
                    IrInst::Copy { dst, src } => {
                        if let Some(d) = vreg_deps.get(&src).cloned() {
                            vreg_deps.insert(dst, d);
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        b_loads.insert(dst, slot);
                        if slot != lp.iv_slot {
                            vreg_deps.insert(dst, HashSet::from([slot]));
                        }
                    }
                    IrInst::UnaryOp {
                        dst,
                        op: IrUnaryOp::Neg,
                        src,
                    } if is_float_inst(&func.vreg_types, inst) => {
                        let d = vreg_deps.get(&src).cloned().unwrap_or_default();
                        vreg_deps.insert(dst, d);
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        if !is_float_inst(&func.vreg_types, inst) {
                            let lr = resolve(lhs);
                            let rr = resolve(rhs);
                            if op == IrBinOp::Add
                                && ((b_loads.get(&lr) == Some(&lp.iv_slot)
                                    && const_ints.get(&rr) == Some(&1))
                                    || (b_loads.get(&rr) == Some(&lp.iv_slot)
                                        && const_ints.get(&lr) == Some(&1)))
                            {
                                b_iv_next.insert(dst);
                            } else {
                                continue 'lp;
                            }
                        } else {
                            let mut d = vreg_deps.get(&lhs).cloned().unwrap_or_default();
                            if let Some(rd) = vreg_deps.get(&rhs) {
                                d.extend(rd.iter().copied());
                            }
                            vreg_deps.insert(dst, d);
                        }
                    }
                    IrInst::Select {
                        dst,
                        cond,
                        then_val,
                        else_val,
                    } if func.vreg_types.get(dst.0 as usize) == Some(&IrType::Float) => {
                        let mut d = vreg_deps.get(&cond).cloned().unwrap_or_default();
                        if let Some(td) = vreg_deps.get(&then_val) {
                            d.extend(td.iter().copied());
                        }
                        if let Some(ed) = vreg_deps.get(&else_val) {
                            d.extend(ed.iter().copied());
                        }
                        vreg_deps.insert(dst, d);
                    }
                    IrInst::StoreSlot { slot, val } => {
                        if slot == lp.iv_slot {
                            if iv_stored || !b_iv_next.contains(&resolve(val)) {
                                continue 'lp;
                            }
                            iv_stored = true;
                        } else {
                            if func.slots.get(slot.0 as usize).map(|(_, t)| *t)
                                != Some(IrType::Float)
                                || float_slots.contains(&slot)
                            {
                                continue 'lp;
                            }
                            float_slots.push(slot);
                            slot_deps.insert(slot, vreg_deps.get(&val).cloned().unwrap_or_default());
                        }
                    }
                    _ => continue 'lp,
                }
            }
            if !iv_stored || float_slots.len() < 2 || float_slots.len() > 16 {
                continue;
            }

            // Partition `float_slots` into connected components via undirected dependency edges.
            let mut visited: HashSet<SlotId> = HashSet::new();
            let mut comps: Vec<Vec<SlotId>> = Vec::new();
            for &s in &float_slots {
                if !visited.insert(s) {
                    continue;
                }
                let mut comp = vec![s];
                let mut queue = vec![s];
                while let Some(u) = queue.pop() {
                    for &v in &float_slots {
                        if visited.contains(&v) {
                            continue;
                        }
                        let linked = slot_deps.get(&u).is_some_and(|d| d.contains(&v))
                            || slot_deps.get(&v).is_some_and(|d| d.contains(&u));
                        if linked {
                            visited.insert(v);
                            comp.push(v);
                            queue.push(v);
                        }
                    }
                }
                // Preserve body store order within each component.
                comp.sort_by_key(|sl| float_slots.iter().position(|x| x == sl).unwrap());
                comps.push(comp);
            }
            let m_lanes = comps.len();
            if !(2..=8).contains(&m_lanes) {
                continue;
            }
            let arity = comps[0].len();
            if !(1..=2).contains(&arity) || comps.iter().any(|c| c.len() != arity) {
                continue;
            }

            // Verify `exit_bb` sums one result slot from each component in left-to-right order,
            // and NO component slot is loaded anywhere else after the loop.
            let all_comp_slots: HashSet<SlotId> = float_slots.iter().copied().collect();
            let exit_blk = &func.blocks[exit_idx];
            let mut e_loads: HashMap<VReg, (SlotId, usize)> = HashMap::new();
            let mut e_chain: HashMap<VReg, (Vec<SlotId>, Vec<usize>, bool)> = HashMap::new(); // (slots, inst_indices, started_from_pos_zero)
            let mut best_sum: Option<(VReg, Vec<SlotId>, Vec<usize>, bool)> = None;
            for (ei, inst) in exit_blk.insts.iter().enumerate() {
                match *inst {
                    IrInst::LoadSlot { dst, slot } if all_comp_slots.contains(&slot) => {
                        e_loads.insert(dst, (slot, ei));
                    }
                    IrInst::BinOp {
                        dst,
                        op: IrBinOp::Add,
                        lhs,
                        rhs,
                    } if is_float_inst(&func.vreg_types, inst) => {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        if const_floats.get(&lr) == Some(&0u64)
                            && let Some(&(rs, r_idx)) = e_loads.get(&rr)
                        {
                            e_chain.insert(dst, (vec![rs], vec![r_idx, ei], true));
                        } else if let (Some(&(ls, l_idx)), Some(&(rs, r_idx))) =
                            (e_loads.get(&lr), e_loads.get(&rr))
                        {
                            let ch = (vec![ls, rs], vec![l_idx, r_idx, ei], false);
                            if ch.0.len() == m_lanes {
                                best_sum = Some((dst, ch.0.clone(), ch.1.clone(), false));
                            }
                            e_chain.insert(dst, ch);
                        } else if let (Some((mut sls, mut idxs, pos_z)), Some(&(rs, r_idx))) =
                            (e_chain.get(&lr).cloned(), e_loads.get(&rr))
                        {
                            sls.push(rs);
                            idxs.push(r_idx);
                            idxs.push(ei);
                            if sls.len() == m_lanes {
                                best_sum = Some((dst, sls.clone(), idxs.clone(), pos_z));
                            }
                            e_chain.insert(dst, (sls, idxs, pos_z));
                        }
                    }
                    _ => {}
                }
            }
            let Some((sum_dst, sum_slots, sum_idxs, started_from_pos_zero)) = best_sum else {
                continue;
            };
            let sum_inst_indices: HashSet<usize> = sum_idxs.into_iter().collect();

            // Reorder `comps` to match the exact left-to-right order of `sum_slots`, and verify
            // every lane selects the same local slot position `res_local_idx`.
            let mut ordered_lanes: Vec<Vec<SlotId>> = Vec::with_capacity(m_lanes);
            let mut res_local_idx_opt: Option<usize> = None;
            let mut used_comps: HashSet<usize> = HashSet::new();
            for &ss in &sum_slots {
                let Some((ci, comp)) = comps
                    .iter()
                    .enumerate()
                    .find(|(ci, c)| !used_comps.contains(ci) && c.contains(&ss))
                else {
                    continue 'lp;
                };
                used_comps.insert(ci);
                let lpos = comp.iter().position(|&x| x == ss).unwrap();
                match res_local_idx_opt {
                    None => res_local_idx_opt = Some(lpos),
                    Some(prev) if prev != lpos => continue 'lp,
                    _ => {}
                }
                ordered_lanes.push(comp.clone());
            }
            let Some(res_local_idx) = res_local_idx_opt else {
                continue;
            };

            // Verify NO component slot is loaded anywhere outside `{body, sum_inst_indices in exit_bb}`.
            let other_reads = func.blocks.iter().enumerate().any(|(bi, blk)| {
                if bi == lp.body_idx {
                    return false;
                }
                blk.insts.iter().enumerate().any(|(ii, inst)| {
                    if bi == exit_idx && sum_inst_indices.contains(&ii) {
                        return false;
                    }
                    matches!(*inst, IrInst::LoadSlot { slot, .. } if all_comp_slots.contains(&slot))
                })
            });
            if other_reads {
                continue;
            }

            // Extract per-lane body instruction slice and verify all `M` lanes lower to the EXACT
            // same `SimdFloatOp` sequence (proves bit-exact structural isomorphism!).
            let extract_lane_insts = |lane: &[SlotId]| -> Vec<IrInst> {
                let lset: HashSet<SlotId> = lane.iter().copied().collect();
                let mut keep_vregs: HashSet<VReg> = HashSet::new();
                // Backward slice from stores to `lane`.
                let mut selected = vec![false; body.insts.len()];
                for (ii, inst) in body.insts.iter().enumerate().rev() {
                    let take = match *inst {
                        IrInst::StoreSlot { slot, .. } => lset.contains(&slot),
                        _ => inst.dst().is_some_and(|d| keep_vregs.contains(&d)),
                    };
                    if take {
                        selected[ii] = true;
                        for op in inst_operands_readonly(inst) {
                            keep_vregs.insert(op);
                        }
                    }
                }
                body.insts
                    .iter()
                    .enumerate()
                    .filter_map(|(ii, inst)| selected[ii].then(|| inst.clone()))
                    .collect()
            };

            let lane_slices: Vec<Vec<IrInst>> =
                ordered_lanes.iter().map(|l| extract_lane_insts(l)).collect();
            // Collect loop-invariant float VRegs used in lane 0 (must be identical across lanes).
            let body_defs: HashSet<VReg> = body.insts.iter().filter_map(IrInst::dst).collect();
            let mut body_inv_inputs: Vec<VReg> = Vec::new();
            for inst in &lane_slices[0] {
                for op in inst_operands_readonly(inst) {
                    let r = resolve(op);
                    if !body_defs.contains(&r)
                        && !const_floats.contains_key(&r)
                        && func.vreg_types.get(r.0 as usize) == Some(&IrType::Float)
                        && def_counts.get(&r) == Some(&1)
                        && match def_block.get(&r) {
                            Some(None) => true,
                            Some(Some(db)) => dom[lp.preheader_idx][*db],
                            None => false,
                        }
                        && !body_inv_inputs.contains(&r)
                    {
                        body_inv_inputs.push(r);
                    }
                }
            }
            let b_cnt = body_inv_inputs.len();
            let inv_map: HashMap<VReg, u8> = body_inv_inputs
                .iter()
                .enumerate()
                .map(|(i, &r)| (r, (1 + i) as u8))
                .collect();
            let state_regs: Vec<u8> = (0..arity).map(|i| (1 + b_cnt + i) as u8).collect();
            let first_scratch = (1 + b_cnt + arity) as u8;

            let Some((ref_ops, body_num_regs)) = lower_float_body_to_simd_ops(
                func,
                &lane_slices[0],
                &ordered_lanes[0],
                &state_regs,
                lp.iv_slot,
                &inv_map,
                &const_floats,
                &copy_src,
                first_scratch,
            ) else {
                continue;
            };
            let all_iso = (1..m_lanes).all(|li| {
                lower_float_body_to_simd_ops(
                    func,
                    &lane_slices[li],
                    &ordered_lanes[li],
                    &state_regs,
                    lp.iv_slot,
                    &inv_map,
                    &const_floats,
                    &copy_src,
                    first_scratch,
                )
                .is_some_and(|(ops, _)| ops == ref_ops)
            });
            if !all_iso {
                continue;
            }

            // Collect initial values of each local slot across all `M` lanes.
            let mut init_per_slot: Vec<Result<u64, Vec<VReg>>> = Vec::with_capacity(arity);
            let mut dynamic_init_groups = 0usize;
            for ai in 0..arity {
                let mut const_vals: Vec<Option<u64>> = Vec::with_capacity(m_lanes);
                let mut vregs_in: Vec<VReg> = Vec::with_capacity(m_lanes);
                for li in 0..m_lanes {
                    let Some(iv) = find_slot_init_before(
                        func,
                        &preds,
                        &dom,
                        ordered_lanes[li][ai],
                        lp.preheader_idx,
                    ) else {
                        continue 'lp;
                    };
                    let ivr = resolve(iv);
                    const_vals.push(const_floats.get(&ivr).copied());
                    vregs_in.push(ivr);
                }
                if let Some(first_c) = const_vals[0]
                    && const_vals.iter().all(|&c| c == Some(first_c))
                {
                    init_per_slot.push(Ok(first_c));
                } else {
                    dynamic_init_groups += 1;
                    init_per_slot.push(Err(vregs_in));
                }
            }
            // Strict IEEE-754 `-0.0` check: either sum started with `+0.0`, OR result slot starts at
            // `+0.0` (an accumulator starting at `+0.0` with `Add` never produces `-0.0`, so `+0.0 + r_0 == r_0`).
            let res_is_pos_zero_acc = matches!(init_per_slot[res_local_idx], Ok(0u64))
                && ref_ops.iter().any(|op| {
                    matches!(
                        *op,
                        SimdFloatOp::Add { lhs, rhs, .. }
                            if lhs == state_regs[res_local_idx] || rhs == state_regs[res_local_idx]
                    )
                });
            if !started_from_pos_zero && !res_is_pos_zero_acc {
                continue;
            }

            // Check register budget for init_ops (`1 + b_cnt + dynamic_init_groups * m_lanes + 2 <= 14`).
            let total_init_inputs = dynamic_init_groups * m_lanes;
            let init_num_regs = if total_init_inputs > 0 {
                (1 + b_cnt + total_init_inputs + 1 + dynamic_init_groups) as u8
            } else {
                (1 + b_cnt + arity) as u8
            };
            let num_regs = body_num_regs.max(init_num_regs);
            if num_regs > 14 {
                continue;
            }

            chosen = Some(SlpPlan {
                lp,
                exit_idx,
                sum_dst,
                sum_inst_indices,
                lanes: ordered_lanes,
                body_inv_inputs,
                body_ops: ref_ops,
                result_reg: state_regs[res_local_idx],
                state_regs,
                init_per_slot,
                num_regs,
            });
            break;
        }

        let Some(plan) = chosen else {
            break;
        };

        let m_lanes = plan.lanes.len();
        let b_cnt = plan.body_inv_inputs.len();
        let mut pre_add = Vec::new();
        let chains_v = fresh_vreg(func, IrType::Int);
        pre_add.push(IrInst::ConstInt {
            dst: chains_v,
            value: m_lanes as i64,
        });
        let steps_v = emit_simple_limit(func, &mut pre_add, plan.lp.limit);
        let mut inputs = plan.body_inv_inputs.clone();
        let mut init_ops: Vec<SimdFloatOp> = Vec::new();

        // Count dynamic groups to lay out scratch regs cleanly above all inputs.
        let dyn_groups: Vec<(usize, &Vec<VReg>)> = plan
            .init_per_slot
            .iter()
            .enumerate()
            .filter_map(|(ai, res)| res.as_ref().err().map(|vs| (ai, vs)))
            .collect();
        let k_const_reg = (1 + b_cnt + dyn_groups.len() * m_lanes) as u8;
        let mut selected_regs: Vec<(usize, u8)> = Vec::new();
        for (gi, &(ai, vs)) in dyn_groups.iter().enumerate() {
            let base_reg = (1 + b_cnt + gi * m_lanes) as u8;
            let sel_reg = k_const_reg + 1 + (gi as u8);
            for &v in vs {
                inputs.push(v);
            }
            init_ops.push(SimdFloatOp::Copy {
                dst: sel_reg,
                src: base_reg,
            });
            for k in 1..m_lanes {
                init_ops.push(SimdFloatOp::Const {
                    dst: k_const_reg,
                    bits: (k as f64).to_bits(),
                });
                init_ops.push(SimdFloatOp::SelectCmp {
                    dst: sel_reg,
                    cmp: 4,
                    lhs: 0,
                    rhs: k_const_reg,
                    then_v: base_reg + (k as u8),
                    else_v: sel_reg,
                });
            }
            selected_regs.push((ai, sel_reg));
        }
        for (ai, sel_reg) in selected_regs {
            init_ops.push(SimdFloatOp::Copy {
                dst: plan.state_regs[ai],
                src: sel_reg,
            });
        }
        for (ai, res) in plan.init_per_slot.iter().enumerate() {
            if let Ok(bits) = *res {
                init_ops.push(SimdFloatOp::Const {
                    dst: plan.state_regs[ai],
                    bits,
                });
            }
        }

        let batch_res = fresh_vreg(func, IrType::Float);
        pre_add.push(IrInst::SimdFloatBatch {
            dst: batch_res,
            chains: chains_v,
            steps: steps_v,
            inputs,
            num_regs: plan.num_regs,
            init_ops,
            body_ops: plan.body_ops,
            result_reg: plan.result_reg,
        });
        let lim_const = match plan.lp.limit {
            SimpleLoopLimit::Const(c) => Some(c),
            _ => None,
        };
        let iv_end = emit_max_zero_vreg(func, &mut pre_add, steps_v, lim_const);
        pre_add.push(IrInst::StoreSlot {
            slot: plan.lp.iv_slot,
            val: iv_end,
        });

        func.blocks[plan.lp.preheader_idx].insts.extend(pre_add);
        func.blocks[plan.lp.preheader_idx].term = IrTerminator::Jump(plan.lp.exit_bb);

        // Replace the exit sum chain with `Copy { dst: sum_dst, src: batch_res }`.
        let old_exit = std::mem::take(&mut func.blocks[plan.exit_idx].insts);
        let mut new_exit = Vec::with_capacity(old_exit.len());
        for (ii, inst) in old_exit.into_iter().enumerate() {
            if plan.sum_inst_indices.contains(&ii) {
                if inst.dst() == Some(plan.sum_dst) {
                    new_exit.push(IrInst::Copy {
                        dst: plan.sum_dst,
                        src: batch_res,
                    });
                }
            } else {
                new_exit.push(inst);
            }
        }
        func.blocks[plan.exit_idx].insts = new_exit;

        report.vector_kernels_recognized += 1;
        remove_dead_code(func, report);
    }
}

/// Recognizes single counted loops updating `2..=8` coupled affine modular state variables
/// sharing a single constant modulus `2 <= M <= i32::MAX` and summing a linear combination of
/// the updated states into an integer accumulator -> `IrInst::CoupledModSum`.
fn recognize_coupled_mod_sum(func: &mut IrFunction, report: &mut OptimizationReport) {
    let mut seen_headers: HashSet<BlockId> = HashSet::new();
    for _ in 0..4 {
        let loops = find_simple_counted_loops(func, &seen_headers);
        if loops.is_empty() {
            break;
        }
        let n = func.blocks.len();
        let indices = block_indices(func);
        let mut preds = vec![Vec::new(); n];
        for (i, blk) in func.blocks.iter().enumerate() {
            for succ in successors(&blk.term) {
                if let Some(&si) = indices.get(&succ) {
                    preds[si].push(i);
                }
            }
        }
        let dom = compute_dominators(func, &indices, &preds);

        let mut def_counts: HashMap<VReg, usize> = HashMap::new();
        let mut def_block: HashMap<VReg, Option<usize>> = HashMap::new();
        let mut const_ints: HashMap<VReg, i64> = HashMap::new();
        let mut copy_src: HashMap<VReg, VReg> = HashMap::new();
        for &p in &func.param_vregs {
            *def_counts.entry(p).or_insert(0) += 1;
            def_block.insert(p, None);
        }
        for (bi, blk) in func.blocks.iter().enumerate() {
            for inst in &blk.insts {
                if let Some(d) = inst.dst() {
                    *def_counts.entry(d).or_insert(0) += 1;
                    def_block.insert(d, Some(bi));
                }
                match *inst {
                    IrInst::ConstInt { dst, value } => {
                        const_ints.insert(dst, value);
                    }
                    IrInst::Copy { dst, src } => {
                        copy_src.insert(dst, src);
                    }
                    _ => {}
                }
            }
        }
        const_ints.retain(|r, _| def_counts.get(r) == Some(&1));
        copy_src.retain(|r, _| def_counts.get(r) == Some(&1));
        let resolve = |mut r: VReg| -> VReg {
            for _ in 0..16 {
                if let Some(&s) = copy_src.get(&r)
                    && s != r
                {
                    r = s;
                } else {
                    break;
                }
            }
            r
        };

        struct CoupledPlan {
            lp: SimpleCountedLoop,
            modulus: i64,
            acc_slot: SlotId,
            state_slots: Vec<SlotId>,
            lane_specs: Vec<(i64, i64, Option<(u8, i64, bool)>, i64)>, // (mul, add, other, acc_weight)
        }

        let mut chosen: Option<CoupledPlan> = None;

        'lp: for lp in loops {
            let body = &func.blocks[lp.body_idx];
            if body.insts.is_empty() || body.insts.len() > 160 {
                continue;
            }
            // Whitelist + identify mod-updated state slots in store order.
            let mut store_counts: HashMap<SlotId, usize> = HashMap::new();
            let mut mod_defs: HashMap<VReg, (VReg, i64)> = HashMap::new();
            let mut state_slots: Vec<SlotId> = Vec::new();
            let mut shared_mod: Option<i64> = None;
            for inst in &body.insts {
                match *inst {
                    IrInst::Nop
                    | IrInst::ConstInt { .. }
                    | IrInst::Copy { .. }
                    | IrInst::LoadSlot { .. }
                    | IrInst::AssertNonZero { .. } => {}
                    IrInst::UnaryOp {
                        op: IrUnaryOp::Neg, ..
                    } if !is_float_inst(&func.vreg_types, inst) => {}
                    IrInst::BinOp { dst, op, lhs, rhs }
                        if !is_float_inst(&func.vreg_types, inst)
                            && matches!(
                                op,
                                IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul | IrBinOp::Mod
                            ) =>
                    {
                        if op == IrBinOp::Mod {
                            let Some(&m) = const_ints.get(&resolve(rhs)) else {
                                continue 'lp;
                            };
                            if !(2..=i32::MAX as i64).contains(&m) {
                                continue 'lp;
                            }
                            mod_defs.insert(dst, (lhs, m));
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        if func.slots.get(slot.0 as usize).map(|(_, t)| *t) != Some(IrType::Int) {
                            continue 'lp;
                        }
                        *store_counts.entry(slot).or_insert(0) += 1;
                        if let Some(&(_, m)) = mod_defs.get(&resolve(val)) {
                            match shared_mod {
                                None => shared_mod = Some(m),
                                Some(pm) if pm != m => continue 'lp,
                                _ => {}
                            }
                            state_slots.push(slot);
                        }
                    }
                    _ => continue 'lp,
                }
            }
            let Some(modulus) = shared_mod else {
                continue;
            };
            if store_counts.get(&lp.iv_slot) != Some(&1)
                || store_counts.values().any(|&c| c != 1)
                || !(2..=8).contains(&state_slots.len())
                || store_counts.len() != state_slots.len() + 2
            {
                continue;
            }
            let acc_slot = *store_counts
                .keys()
                .find(|&&s| s != lp.iv_slot && !state_slots.contains(&s))
                .unwrap();

            // Verify all state slots are dead outside `{header, body}`!
            let states_live_out = func.blocks.iter().enumerate().any(|(bi, blk)| {
                if bi == lp.header_idx || bi == lp.body_idx {
                    return false;
                }
                blk.insts
                    .iter()
                    .any(|inst| matches!(*inst, IrInst::LoadSlot { slot, .. } if state_slots.contains(&slot)))
            });
            if states_live_out {
                continue;
            }

            // Symbolic linear combination over: `old(k)`, `new(k)`, `acc`, constant.
            #[derive(Clone)]
            struct CmpLin {
                has_acc: bool,
                terms: Vec<(u8, bool, i64)>, // (lane_idx, is_new, coeff)
                const_val: i64,
            }
            impl CmpLin {
                fn as_const(&self) -> Option<i64> {
                    (!self.has_acc && self.terms.is_empty()).then_some(self.const_val)
                }
                fn combine(mut a: Vec<(u8, bool, i64)>, b: &[(u8, bool, i64)], sign: i64) -> Vec<(u8, bool, i64)> {
                    for &(k, is_n, c) in b {
                        let sc = c.wrapping_mul(sign);
                        if let Some(e) = a.iter_mut().find(|(ek, en, _)| *ek == k && *en == is_n) {
                            e.2 = e.2.wrapping_add(sc);
                        } else {
                            a.push((k, is_n, sc));
                        }
                    }
                    a.retain(|(_, _, c)| *c != 0);
                    a
                }
            }

            let dom_pre = |r: VReg| -> bool {
                let rr = resolve(r);
                def_counts.get(&rr) == Some(&1)
                    && match def_block.get(&rr) {
                        Some(None) => true,
                        Some(Some(db)) => dom[lp.preheader_idx][*db],
                        None => false,
                    }
            };

            let mut vals: HashMap<VReg, CmpLin> = HashMap::new();
            let mut iv_vregs: HashSet<VReg> = HashSet::new();
            let mut iv_next: HashSet<VReg> = HashSet::new();
            let mut stored_state: Vec<bool> = vec![false; state_slots.len()];
            let mut parsed_lanes: Vec<Option<(i64, i64, Option<(u8, i64, bool)>)>> =
                vec![None; state_slots.len()];
            let mut acc_weights: Option<Vec<i64>> = None;
            let mut iv_ok = false;

            let lookup = |r: VReg, vals: &HashMap<VReg, CmpLin>| -> Option<CmpLin> {
                let rr = resolve(r);
                if let Some(v) = vals.get(&rr) {
                    return Some(v.clone());
                }
                if let Some(&c) = const_ints.get(&rr)
                    && dom_pre(rr)
                {
                    return Some(CmpLin {
                        has_acc: false,
                        terms: Vec::new(),
                        const_val: c,
                    });
                }
                None
            };

            for inst in &body.insts {
                match *inst {
                    IrInst::Nop | IrInst::AssertNonZero { .. } => {}
                    IrInst::ConstInt { dst, value } => {
                        vals.insert(
                            dst,
                            CmpLin {
                                has_acc: false,
                                terms: Vec::new(),
                                const_val: value,
                            },
                        );
                    }
                    IrInst::Copy { dst, src } => {
                        let sr = resolve(src);
                        if iv_vregs.contains(&sr) {
                            iv_vregs.insert(dst);
                        } else if iv_next.contains(&sr) {
                            iv_next.insert(dst);
                        } else if let Some(v) = lookup(sr, &vals) {
                            vals.insert(dst, v);
                        }
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        if slot == lp.iv_slot {
                            iv_vregs.insert(dst);
                        } else if slot == acc_slot {
                            vals.insert(
                                dst,
                                CmpLin {
                                    has_acc: true,
                                    terms: Vec::new(),
                                    const_val: 0,
                                },
                            );
                        } else if let Some(k) = state_slots.iter().position(|&s| s == slot) {
                            vals.insert(
                                dst,
                                CmpLin {
                                    has_acc: false,
                                    terms: vec![(k as u8, stored_state[k], 1)],
                                    const_val: 0,
                                },
                            );
                        } else {
                            continue 'lp;
                        }
                    }
                    IrInst::UnaryOp {
                        dst,
                        op: IrUnaryOp::Neg,
                        src,
                    } => {
                        let Some(mut v) = lookup(src, &vals) else {
                            continue 'lp;
                        };
                        if v.has_acc {
                            continue 'lp;
                        }
                        for (_, _, c) in &mut v.terms {
                            *c = c.wrapping_neg();
                        }
                        v.const_val = v.const_val.wrapping_neg();
                        vals.insert(dst, v);
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        let lr = resolve(lhs);
                        let rr = resolve(rhs);
                        if op == IrBinOp::Add
                            && ((iv_vregs.contains(&lr) && const_ints.get(&rr) == Some(&1))
                                || (iv_vregs.contains(&rr) && const_ints.get(&lr) == Some(&1)))
                        {
                            iv_next.insert(dst);
                            continue;
                        }
                        if op == IrBinOp::Mod {
                            // Find which state slot this mod defines (must match the next unstored state).
                            let Some(k) = state_slots.iter().position(|&s| {
                                body.insts.iter().any(|i| {
                                    matches!(*i, IrInst::StoreSlot { slot, val } if slot == s && resolve(val) == dst)
                                })
                            }) else {
                                continue 'lp;
                            };
                            let Some(expr) = lookup(lr, &vals) else {
                                continue 'lp;
                            };
                            if expr.has_acc || expr.const_val < 0 {
                                continue 'lp;
                            }
                            let mut mul_k = 0i64;
                            let mut other_opt: Option<(u8, i64, bool)> = None;
                            for &(idx_l, is_n, coeff) in &expr.terms {
                                if coeff < 0 {
                                    continue 'lp;
                                }
                                if idx_l as usize == k && !is_n {
                                    mul_k = mul_k.checked_add(coeff).unwrap_or(-1);
                                    if mul_k < 0 {
                                        continue 'lp;
                                    }
                                } else {
                                    if is_n && (idx_l as usize) >= k {
                                        continue 'lp;
                                    }
                                    if other_opt.is_some() {
                                        continue 'lp;
                                    }
                                    other_opt = Some((idx_l, coeff, is_n));
                                }
                            }
                            let other_coeff = other_opt.map(|(_, c, _)| c).unwrap_or(0);
                            let max_dividend = (modulus as i128 - 1)
                                * (mul_k as i128 + other_coeff as i128)
                                + (expr.const_val as i128);
                            if max_dividend > i64::MAX as i128 {
                                continue 'lp;
                            }
                            let mul_m = mul_k % modulus;
                            let add_m = expr.const_val % modulus;
                            let other_m = other_opt.and_then(|(idx_l, c, is_n)| {
                                let cm = c % modulus;
                                (cm != 0).then_some((idx_l, cm, is_n))
                            });
                            parsed_lanes[k] = Some((mul_m, add_m, other_m));
                            vals.insert(
                                dst,
                                CmpLin {
                                    has_acc: false,
                                    terms: vec![(k as u8, true, 1)],
                                    const_val: 0,
                                },
                            );
                            continue;
                        }
                        let (Some(lv), Some(rv)) = (lookup(lr, &vals), lookup(rr, &vals)) else {
                            continue 'lp;
                        };
                        match op {
                            IrBinOp::Add => {
                                if lv.has_acc && rv.has_acc {
                                    continue 'lp;
                                }
                                vals.insert(
                                    dst,
                                    CmpLin {
                                        has_acc: lv.has_acc || rv.has_acc,
                                        terms: CmpLin::combine(lv.terms, &rv.terms, 1),
                                        const_val: lv.const_val.wrapping_add(rv.const_val),
                                    },
                                );
                            }
                            IrBinOp::Sub => {
                                if rv.has_acc {
                                    continue 'lp;
                                }
                                vals.insert(
                                    dst,
                                    CmpLin {
                                        has_acc: lv.has_acc,
                                        terms: CmpLin::combine(lv.terms, &rv.terms, -1),
                                        const_val: lv.const_val.wrapping_sub(rv.const_val),
                                    },
                                );
                            }
                            IrBinOp::Mul => {
                                let (fac, mut base) = if let Some(c) = lv.as_const() {
                                    if rv.has_acc {
                                        continue 'lp;
                                    }
                                    (c, rv)
                                } else if let Some(c) = rv.as_const() {
                                    if lv.has_acc {
                                        continue 'lp;
                                    }
                                    (c, lv)
                                } else {
                                    continue 'lp;
                                };
                                for (_, _, c) in &mut base.terms {
                                    *c = c.wrapping_mul(fac);
                                }
                                base.terms.retain(|(_, _, c)| *c != 0);
                                base.const_val = base.const_val.wrapping_mul(fac);
                                vals.insert(dst, base);
                            }
                            _ => continue 'lp,
                        }
                    }
                    IrInst::StoreSlot { slot, val } => {
                        let vr = resolve(val);
                        if slot == lp.iv_slot && iv_next.contains(&vr) {
                            iv_ok = true;
                        } else if let Some(k) = state_slots.iter().position(|&s| s == slot) {
                            let Some(v) = lookup(vr, &vals) else {
                                continue 'lp;
                            };
                            if v.has_acc
                                || v.const_val != 0
                                || v.terms != vec![(k as u8, true, 1)]
                                || parsed_lanes[k].is_none()
                            {
                                continue 'lp;
                            }
                            stored_state[k] = true;
                        } else if slot == acc_slot {
                            let Some(v) = lookup(vr, &vals) else {
                                continue 'lp;
                            };
                            if !v.has_acc || v.const_val != 0 || v.terms.is_empty() {
                                continue 'lp;
                            }
                            let mut weights = vec![0i64; state_slots.len()];
                            for &(idx_l, is_n, c) in &v.terms {
                                if !is_n {
                                    continue 'lp;
                                }
                                weights[idx_l as usize] = weights[idx_l as usize].wrapping_add(c);
                            }
                            if weights.iter().all(|&w| w == 0) {
                                continue 'lp;
                            }
                            acc_weights = Some(weights);
                        } else {
                            continue 'lp;
                        }
                    }
                    _ => continue 'lp,
                }
            }

            if !iv_ok || !stored_state.iter().all(|&b| b) {
                continue;
            }
            let Some(weights) = acc_weights else {
                continue;
            };
            let mut lane_specs = Vec::with_capacity(state_slots.len());
            for (k, pl) in parsed_lanes.into_iter().enumerate() {
                let Some((mul_m, add_m, other_m)) = pl else {
                    continue 'lp;
                };
                lane_specs.push((mul_m, add_m, other_m, weights[k]));
            }

            chosen = Some(CoupledPlan {
                lp,
                modulus,
                acc_slot,
                state_slots,
                lane_specs,
            });
            break;
        }

        let Some(plan) = chosen else {
            break;
        };
        seen_headers.insert(plan.lp.header_id);

        // Emit runtime guard `0 <= init_k < modulus` for every lane in `preheader`,
        // jumping to `fast_bb` with `CoupledModSum` or falling back to `header_id`.
        let fast_bb = next_block_id(func);
        let mut pre_add = Vec::new();
        let zero = fresh_vreg(func, IrType::Int);
        pre_add.push(IrInst::ConstInt {
            dst: zero,
            value: 0,
        });
        let mod_v = fresh_vreg(func, IrType::Int);
        pre_add.push(IrInst::ConstInt {
            dst: mod_v,
            value: plan.modulus,
        });
        let mut guard: Option<VReg> = None;
        let mut lanes: Vec<CoupledModLane> = Vec::with_capacity(plan.state_slots.len());
        for (&slot, &(mul, add, other, acc_weight)) in
            plan.state_slots.iter().zip(plan.lane_specs.iter())
        {
            let init = fresh_vreg(func, IrType::Int);
            pre_add.push(IrInst::LoadSlot { dst: init, slot });
            let ge0 = fresh_vreg(func, IrType::Bool);
            pre_add.push(IrInst::BinOp {
                dst: ge0,
                op: IrBinOp::Gte,
                lhs: init,
                rhs: zero,
            });
            let ltm = fresh_vreg(func, IrType::Bool);
            pre_add.push(IrInst::BinOp {
                dst: ltm,
                op: IrBinOp::Lt,
                lhs: init,
                rhs: mod_v,
            });
            let in_r = fresh_vreg(func, IrType::Bool);
            pre_add.push(IrInst::BinOp {
                dst: in_r,
                op: IrBinOp::And,
                lhs: ge0,
                rhs: ltm,
            });
            guard = Some(match guard {
                None => in_r,
                Some(prev) => {
                    let g = fresh_vreg(func, IrType::Bool);
                    pre_add.push(IrInst::BinOp {
                        dst: g,
                        op: IrBinOp::And,
                        lhs: prev,
                        rhs: in_r,
                    });
                    g
                }
            });
            lanes.push(CoupledModLane {
                init,
                mul,
                add,
                other,
                acc_weight,
            });
        }

        let lim_const = match plan.lp.limit {
            SimpleLoopLimit::Const(c) => Some(c),
            _ => None,
        };
        let mut fast_insts = Vec::new();
        let lim_v = emit_simple_limit(func, &mut fast_insts, plan.lp.limit);
        let sum_v = fresh_vreg(func, IrType::Int);
        fast_insts.push(IrInst::CoupledModSum {
            dst: sum_v,
            modulus: plan.modulus,
            steps: lim_v,
            lanes,
        });
        let acc_old = fresh_vreg(func, IrType::Int);
        fast_insts.push(IrInst::LoadSlot {
            dst: acc_old,
            slot: plan.acc_slot,
        });
        let acc_new = fresh_vreg(func, IrType::Int);
        fast_insts.push(IrInst::BinOp {
            dst: acc_new,
            op: IrBinOp::Add,
            lhs: acc_old,
            rhs: sum_v,
        });
        fast_insts.push(IrInst::StoreSlot {
            slot: plan.acc_slot,
            val: acc_new,
        });
        let iv_end = emit_max_zero_vreg(func, &mut fast_insts, lim_v, lim_const);
        fast_insts.push(IrInst::StoreSlot {
            slot: plan.lp.iv_slot,
            val: iv_end,
        });

        func.blocks[plan.lp.preheader_idx].insts.extend(pre_add);
        func.blocks[plan.lp.preheader_idx].term = IrTerminator::Branch {
            cond: guard.unwrap(),
            then_bb: fast_bb,
            else_bb: plan.lp.header_id,
        };
        func.blocks.push(IrBlock {
            id: fast_bb,
            label: "coupled_mod_fast".into(),
            insts: fast_insts,
            term: IrTerminator::Jump(plan.lp.exit_bb),
        });
        report.vector_kernels_recognized += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Target;
    use crate::ir::{format_ir, lower_program};
    use TranslationValidationVerdict::*;

    const SOLVER: SolverMode = SolverMode::Builtin;

    fn lower(src: &str) -> IrProgram {
        let (_, checked) = crate::compile_source("opt.clarity", src, &[Target::Rust]).unwrap();
        lower_program(&checked).unwrap()
    }

    fn optimized(before: &IrProgram) -> (IrProgram, OptimizationReport) {
        let mut after = before.clone();
        let report = optimize_program(&mut after, SOLVER);
        for f in &after.functions {
            assert_eq!(f.blocks[0].id, BlockId(0));
            let indices = block_indices(f);
            for block in &f.blocks {
                for id in successors(&block.term) {
                    assert!(indices.contains_key(&id));
                }
            }
        }
        (after, report)
    }

    fn verdict<'a>(
        results: &'a [TranslationValidationOutcome],
        name: &str,
    ) -> &'a TranslationValidationVerdict {
        &results
            .iter()
            .find(|r| r.function.ends_with(name))
            .unwrap()
            .verdict
    }

    #[test]
    fn only_removes_divisor_checks_with_proof() {
        let before = lower(
            r#"
pure function safeDiv(a: Integer, b: Integer) returns Integer
    require b != 0
{
    return a / b
}
pure function rawDiv(a: Integer, b: Integer) returns Integer {
    return a / b
}
"#,
        );
        let (after, report) = optimized(&before);
        assert_eq!(report.eliminated_checks.len(), 1);
        let check = &report.eliminated_checks[0];
        assert!(check.function.ends_with("safeDiv"));
        assert_eq!(check.block, BlockId(0));
        assert_eq!(check.kind, "AssertNonZero");
        assert_eq!(check.reason, "division by zero");
        assert_eq!(format_ir(&after).matches("assert.nonzero").count(), 1);
        let results = validate_translation(&before, &after, SOLVER);
        assert_eq!(verdict(&results, "safeDiv"), &ProvedEquivalent);
        assert_eq!(verdict(&results, "rawDiv"), &ProvedEquivalent);
    }

    #[test]
    fn prunes_impossible_branch_and_validates_the_live_return() {
        let before = lower(
            r#"
pure function positive(x: Integer) returns Integer
    require x > 0
{
    if x <= 0 {
        return -1
    } else {
        return x + 1
    }
}
"#,
        );
        let (after, report) = optimized(&before);
        assert_eq!(report.branches_pruned, 1);
        assert!(report.unreachable_blocks_removed >= 1);
        assert_eq!(after.functions[0].blocks.len(), 2);
        assert!(!format_ir(&after).contains("br %"));
        assert_eq!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            ProvedEquivalent
        );
    }

    #[test]
    fn folds_constants_and_detects_a_changed_return() {
        let before = lower("pure function answer() returns Integer {\n return 2 + 3 * 4\n}");
        let (mut after, report) = optimized(&before);
        assert_eq!(report.constants_folded, 2);
        assert_eq!(report.dead_insts_removed, 4);
        let results = validate_translation(&before, &after, SOLVER);
        assert_eq!(results[0].verdict, ProvedEquivalent);
        let [IrInst::ConstInt { value, .. }] = after.functions[0].blocks[0].insts.as_mut_slice()
        else {
            panic!("expected a single constant")
        };
        assert_eq!(*value, 14);
        *value = 15;
        assert!(matches!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            Mismatch(_)
        ));
    }

    #[test]
    fn carries_branch_facts_through_slots_but_forgets_them_at_joins() {
        let before = lower(
            r#"
pure function guarded(x: Integer) returns Integer {
    mutable y = 0
    if x != 0 {
        set y to x
        return 12 / y
    }
    return 0
}
pure function merged(x: Integer) returns Integer {
    mutable y = 0
    if x != 0 {
        set y to x
    }
    return 12 / y
}
"#,
        );
        let (after, report) = optimized(&before);
        assert_eq!(report.eliminated_checks.len(), 1);
        assert!(report.eliminated_checks[0].function.ends_with("guarded"));
        assert_eq!(format_ir(&after).matches("assert.nonzero").count(), 1);
        for result in validate_translation(&before, &after, SOLVER) {
            assert_eq!(result.verdict, ProvedEquivalent);
        }
    }

    #[test]
    fn validates_boolean_results_on_both_paths() {
        let before = lower(
            r#"
pure function choose(flag: Boolean, x: Integer) returns Boolean {
    mutable result = false
    if flag {
        set result to x > 0
    } else {
        set result to not flag
    }
    return result
}
"#,
        );
        let (mut after, _) = optimized(&before);
        assert_eq!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            ProvedEquivalent
        );
        let mut mutated = false;
        if let IrTerminator::Branch {
            then_bb, else_bb, ..
        } = &mut after.functions[0].blocks[0].term
        {
            std::mem::swap(then_bb, else_bb);
            mutated = true;
        } else {
            for inst in &mut after.functions[0].blocks[0].insts {
                if let IrInst::Select {
                    then_val, else_val, ..
                } = inst
                {
                    std::mem::swap(then_val, else_val);
                    mutated = true;
                    break;
                }
            }
        }
        assert!(mutated, "expected a branch or select to mutate");
        assert!(matches!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            Mismatch(_)
        ));
    }

    #[test]
    fn folds_signed_operations_with_machine_semantics() {
        for (expr, expected) in [
            ("-17 / 5", -3),
            ("-17 % 5", -2),
            ("-1 minus 50 percent rounded to nearest", 0),
            ("-1 minus 49 percent rounded to nearest", -1),
            ("-5 plus 20 percent rounded to nearest", -6),
            (
                "9223372036854775807 plus 100 percent rounded to nearest",
                -2,
            ),
            ("9223372036854775807 + 1", i64::MIN),
            ("clamp 111 between 0 and 100", 100),
        ] {
            let before = lower(&format!(
                "pure function calc() returns Integer {{\n return {expr}\n}}"
            ));
            let (after, _) = optimized(&before);
            assert!(
                matches!(after.functions[0].blocks[0].insts.as_slice(),
                [IrInst::ConstInt { value, .. }] if *value == expected),
                "{expr}: {}",
                format_ir(&after)
            );
            assert_eq!(
                validate_translation(&before, &after, SOLVER)[0].verdict,
                ProvedEquivalent,
                "{expr}"
            );
        }
    }

    #[test]
    fn never_assumes_mathematical_addition_cannot_wrap() {
        let before = lower(
            r#"
pure function wrapped(x: Integer) returns Integer
    require x > 0
{
    if x + 1 < 0 {
        return 1
    }
    return 0
}
"#,
        );
        let (_, report) = optimized(&before);
        assert_eq!(report.branches_pruned, 0);
    }

    #[test]
    fn proves_computed_divisor_and_rejects_changed_arithmetic() {
        let before = lower(
            r#"
pure function divide(x: Integer) returns Integer
    require x > 0
{
    let divisor = x + 1
    return 12 / divisor
}
"#,
        );
        let (mut after, report) = optimized(&before);
        assert_eq!(report.eliminated_checks.len(), 1);
        assert_eq!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            ProvedEquivalent
        );
        for inst in &mut after.functions[0].blocks[0].insts {
            if let IrInst::ConstInt { value, .. } = inst
                && *value == 1
            {
                *value = 2;
            }
        }
        let results = validate_translation(&before, &after, SOLVER);
        assert!(matches!(results[0].verdict, Mismatch(_)), "{results:?}");
    }

    #[test]
    fn folds_boolean_branches_and_follows_copy_chains() {
        let mut before = lower(
            r#"
pure function choose() returns Integer {
    if not false and 2 < 3 {
        return 7
    }
    return 9
}
"#,
        );
        let f = &mut before.functions[0];
        let block = &mut f.blocks[0];
        let IrTerminator::Branch { cond, .. } = &mut block.term else {
            panic!()
        };
        for _ in 0..2 {
            let dst = VReg(f.vreg_types.len() as u32);
            f.vreg_types.push(IrType::Bool);
            block.insts.push(IrInst::Copy { dst, src: *cond });
            *cond = dst;
        }
        let (after, report) = optimized(&before);
        assert_eq!(report.copies_propagated, 2);
        assert_eq!(report.branches_pruned, 1);
        assert!(after.functions[0].blocks[0].insts.is_empty());
        assert_eq!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            ProvedEquivalent
        );
    }

    #[test]
    fn bounds_require_both_lower_and_upper_proofs() {
        let mut program = lower("function main() {}");
        let f = &mut program.functions[0];
        f.vreg_types = vec![IrType::Int, IrType::Ptr, IrType::Int, IrType::Int];
        let insts = &mut f.blocks[0].insts;
        insts.extend([
            IrInst::ConstInt {
                dst: VReg(0),
                value: 0,
            },
            IrInst::ListNew {
                dst: VReg(1),
                elems: vec![VReg(0)],
            },
            IrInst::ConstInt {
                dst: VReg(2),
                value: -1,
            },
            IrInst::ConstInt {
                dst: VReg(3),
                value: 1,
            },
        ]);
        for idx in [VReg(0), VReg(2), VReg(3)] {
            insts.push(IrInst::AssertInBounds {
                list: VReg(1),
                idx,
                reason: format!("index {}", idx.0),
            });
        }
        let (after, report) = optimized(&program);
        assert_eq!(report.eliminated_checks.len(), 1);
        assert_eq!(report.eliminated_checks[0].kind, "AssertInBounds");
        assert_eq!(report.eliminated_checks[0].reason, "index 0");
        assert_eq!(
            after.functions[0].blocks[0]
                .insts
                .iter()
                .filter(|i| matches!(i, IrInst::AssertInBounds { .. }))
                .count(),
            2
        );
    }

    #[test]
    fn shares_repeated_subexpressions_across_slot_updates() {
        let updates = "    set y to y + y\n".repeat(18);
        let before = lower(&format!(
            "pure function scale(x: Integer) returns Integer {{\n    mutable y = x\n{updates}    return y\n}}"
        ));
        let (after, _) = optimized(&before);
        assert_eq!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            ProvedEquivalent
        );
    }

    #[test]
    fn proves_bounds_from_a_list_contract_and_invalidates_aliased_lengths() {
        let mut before = lower(
            r#"
pure function at(items: List of Integer, index: Integer) returns Integer
    require index >= 0
    require index < size of items
{
    return index
}
"#,
        );
        let f = &mut before.functions[0];
        let list = f.param_vregs[0];
        let idx = f.param_vregs[1];
        let alias = VReg(f.vreg_types.len() as u32);
        f.vreg_types.push(IrType::Ptr);
        f.blocks[0].insts.extend([
            IrInst::AssertInBounds {
                list,
                idx,
                reason: "contract".into(),
            },
            IrInst::Copy {
                dst: alias,
                src: list,
            },
            IrInst::ListAppend {
                list: alias,
                val: idx,
            },
            IrInst::AssertInBounds {
                list,
                idx,
                reason: "changed".into(),
            },
        ]);
        let (after, report) = optimized(&before);
        assert_eq!(report.eliminated_checks.len(), 1);
        assert_eq!(report.eliminated_checks[0].reason, "contract");
        assert!(
            after.functions[0].blocks[0]
                .insts
                .iter()
                .any(|i| matches!(i, IrInst::ListAppend { .. }))
        );
        assert!(matches!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            Skipped(_)
        ));
    }

    #[test]
    fn never_carries_initial_slot_values_around_a_loop() {
        let before = lower(
            r#"
pure function counter(n: Integer) returns Integer {
    mutable x = 1
    for each i from 0 to n {
        set x to 10 / x
        set x to 0
    }
    return x
}
"#,
        );
        let (after, report) = optimized(&before);
        assert!(report.eliminated_checks.is_empty());
        assert!(format_ir(&after).contains("assert.nonzero"));
        assert!(matches!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            Skipped(_)
        ));
    }

    #[test]
    fn validates_traps_even_when_the_division_result_is_dead() {
        let mut before = lower(
            r#"
pure function unused(x: Integer) returns Integer {
    let ignored = 10 / x
    return 1
}
"#,
        );
        // Drop the local's store so the quotient has no users in either program.
        before.functions[0].blocks[0].insts.retain(|i| {
            !matches!(
                i,
                IrInst::StoreSlot {
                    slot: SlotId(1),
                    ..
                }
            )
        });
        let (mut after, _) = optimized(&before);
        assert_eq!(
            validate_translation(&before, &after, SOLVER)[0].verdict,
            ProvedEquivalent
        );
        after.functions[0].blocks[0].insts.retain(|i| {
            !matches!(
                i,
                IrInst::AssertNonZero { .. }
                    | IrInst::BinOp {
                        op: IrBinOp::Div,
                        ..
                    }
            )
        });
        let results = validate_translation(&before, &after, SOLVER);
        assert!(
            matches!(&results[0].verdict, Mismatch(witness) if witness.contains("x = 0")),
            "{results:?}"
        );
    }

    #[test]
    fn proves_example_integer_functions_and_preserves_native_output() {
        let path = std::path::Path::new("examples/formal-verification");
        let (_, checked) = crate::compile_path(path, &[Target::Rust]).unwrap();
        let before = lower_program(&checked).unwrap();
        let (after, _) = optimized(&before);
        let results = validate_translation(&before, &after, SOLVER);
        assert_eq!(results.len(), before.functions.len());
        assert!(
            results.iter().all(|r| !matches!(r.verdict, Mismatch(_))),
            "{results:?}"
        );
        for name in ["applyDiscount", "clampPercent", "quarterOf"] {
            assert_eq!(verdict(&results, name), &ProvedEquivalent, "{results:?}");
        }
        for name in ["countSteps", "topFivePositive", "formatReceipt", "main"] {
            assert!(matches!(verdict(&results, name), Skipped(_)));
        }
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let original = run_native(&before);
            assert!(original.status.success(), "{original:?}");
            assert_eq!(original.stdout, b"pct=100 total=2000 quarter=Q4 steps=4 top=5 receipt=[AUDIT:quote] subtotal=2500 discount=20% total=2000\n");
            assert_eq!(run_native(&after), original);
        }
    }

    #[test]
    fn inlines_single_block_leaf_and_multi_block_pure_functions_without_inlining_recursion() {
        let before = lower(
            r#"
pure function step(x: Integer, y: Integer) returns Integer {
    return x * 3 + y - 1
}
pure function work(n: Integer) returns Integer {
    mutable acc = 0
    mutable i = 0
    while i < n {
        set acc to step(acc, i)
        set i to i + 1
    }
    return acc
}
pure function absVal(x: Integer) returns Integer {
    if x < 0 {
        return -x
    }
    return x
}
pure function dist(a: Integer, b: Integer) returns Integer {
    return absVal(a - b)
}
pure function isEven(n: Integer) returns Boolean {
    if n == 0 {
        return true
    }
    return isOdd(n - 1)
}
pure function isOdd(n: Integer) returns Boolean {
    if n == 0 {
        return false
    }
    return isEven(n - 1)
}
"#,
        );
        let before_work_blocks = before
            .functions
            .iter()
            .find(|f| f.name.ends_with("work"))
            .unwrap()
            .blocks
            .len();
        let (after, report) = optimized(&before);
        assert!(
            report.functions_inlined >= 2,
            "expected at least 2 inlined calls, got {}",
            report.functions_inlined
        );

        let work = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("work"))
            .unwrap();
        assert_eq!(
            work.blocks.len(),
            before_work_blocks,
            "single-block leaf inlining should add zero extra blocks"
        );
        assert!(
            work.blocks
                .iter()
                .all(|b| b.insts.iter().all(|i| !matches!(i, IrInst::Call { .. }))),
            "expected zero Call instructions remaining in work:\n{}",
            format_ir(&after)
        );

        let dist = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("dist"))
            .unwrap();
        assert!(
            dist.blocks
                .iter()
                .all(|b| b.insts.iter().all(|i| !matches!(i, IrInst::Call { .. }))),
            "expected absVal to be inlined into dist:\n{}",
            format_ir(&after)
        );

        // Mutual recursion must never be inlined.
        for rec_name in ["isEven", "isOdd"] {
            let f = after
                .functions
                .iter()
                .find(|f| f.name.ends_with(rec_name))
                .unwrap();
            assert!(
                f.blocks
                    .iter()
                    .any(|b| b.insts.iter().any(|i| matches!(i, IrInst::Call { .. }))),
                "mutual recursion in {rec_name} must keep its Call"
            );
        }

        let results = validate_translation(&before, &after, SOLVER);
        assert_eq!(verdict(&results, "step"), &ProvedEquivalent);
        assert_eq!(verdict(&results, "absVal"), &ProvedEquivalent);
        assert_eq!(verdict(&results, "dist"), &ProvedEquivalent);
        assert!(results.iter().all(|r| !matches!(r.verdict, Mismatch(_))));
    }

    #[test]
    fn promotes_immutable_parameter_and_let_slots_but_preserves_mutables() {
        let before = lower(
            r#"
pure function fib(n: Integer) returns Integer {
    if n <= 1 {
        return n
    }
    return fib(n - 1) + fib(n - 2)
}
pure function mixed(x: Integer, flag: Boolean) returns Integer {
    let base = x + 10
    mutable out = base
    if flag {
        set out to base * 2
    }
    return out
}
"#,
        );
        let (after, _) = optimized(&before);

        let fib = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("fib"))
            .unwrap();
        for block in &fib.blocks {
            for inst in &block.insts {
                assert!(
                    !matches!(inst, IrInst::LoadSlot { .. } | IrInst::StoreSlot { .. }),
                    "expected zero LoadSlot/StoreSlot in fib, found {inst:?}:\n{}",
                    format_ir(&after)
                );
            }
        }

        let mixed = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("mixed"))
            .unwrap();
        // Parameter slots x, flag and immutable let base are promoted; only mutable out uses a slot.
        let mut used_slots = HashSet::new();
        for block in &mixed.blocks {
            for inst in &block.insts {
                match *inst {
                    IrInst::LoadSlot { slot, .. } | IrInst::StoreSlot { slot, .. } => {
                        used_slots.insert(slot);
                    }
                    _ => {}
                }
            }
        }
        assert_eq!(
            used_slots.len(),
            1,
            "expected only the mutable slot in mixed, got {used_slots:?}:\n{}",
            format_ir(&after)
        );

        let results = validate_translation(&before, &after, SOLVER);
        assert_eq!(verdict(&results, "mixed"), &ProvedEquivalent);
        assert!(results.iter().all(|r| !matches!(r.verdict, Mismatch(_))));
    }

    #[test]
    fn simplifies_algebraic_identities_and_validates_wrapping_equivalence() {
        let int_cases = [
            "x + 0",
            "0 + x",
            "x - 0",
            "x - x",
            "x * 1",
            "1 * x",
            "x * 0",
            "0 * x",
            "x / 1",
            "x % 1",
            "-(-x)",
        ];
        for expr in int_cases {
            let before = lower(&format!(
                "pure function f(x: Integer) returns Integer {{\n    return {expr}\n}}"
            ));
            let (after, _) = optimized(&before);
            let f = &after.functions[0];
            assert!(
                f.blocks[0].insts.iter().all(|i| !matches!(
                    i,
                    IrInst::BinOp { .. }
                        | IrInst::UnaryOp { .. }
                        | IrInst::AssertNonZero { .. }
                        | IrInst::LoadSlot { .. }
                        | IrInst::StoreSlot { .. }
                )),
                "expected algebraic simplification for `{expr}`, got:\n{}",
                format_ir(&after)
            );
            assert_eq!(
                validate_translation(&before, &after, SOLVER)[0].verdict,
                ProvedEquivalent,
                "failed translation validation for `{expr}`"
            );
        }

        let cmp_cases = ["x == x", "x != x", "x < x", "x > x", "x <= x", "x >= x"];
        for expr in cmp_cases {
            let before = lower(&format!(
                "pure function f(x: Integer) returns Boolean {{\n    return {expr}\n}}"
            ));
            let (after, _) = optimized(&before);
            assert!(
                matches!(
                    after.functions[0].blocks[0].insts.as_slice(),
                    [IrInst::ConstBool { .. }]
                ),
                "expected single ConstBool for `{expr}`, got:\n{}",
                format_ir(&after)
            );
            assert_eq!(
                validate_translation(&before, &after, SOLVER)[0].verdict,
                ProvedEquivalent,
                "failed translation validation for `{expr}`"
            );
        }

        let bool_cases = [
            "not (not b)",
            "true and b",
            "b and true",
            "false and b",
            "b and false",
            "false or b",
            "b or false",
            "true or b",
            "b or true",
        ];
        for expr in bool_cases {
            let before = lower(&format!(
                "pure function f(b: Boolean) returns Boolean {{\n    return {expr}\n}}"
            ));
            let (after, _) = optimized(&before);
            assert!(
                after.functions[0].blocks[0].insts.iter().all(|i| !matches!(
                    i,
                    IrInst::BinOp { .. } | IrInst::UnaryOp { .. }
                )),
                "expected boolean simplification for `{expr}`, got:\n{}",
                format_ir(&after)
            );
            assert_eq!(
                validate_translation(&before, &after, SOLVER)[0].verdict,
                ProvedEquivalent,
                "failed translation validation for `{expr}`"
            );
        }
    }

    #[test]
    fn licm_hoists_loop_invariant_code_without_hoisting_trapping_divisions() {
        let before = lower(
            r#"
pure function loopWork(n: Integer, k: Integer, d: Integer) returns Integer {
    mutable acc = 0
    mutable i = 0
    while i < n {
        let stride = k * 3 + 1
        let q = 100 / d
        set acc to acc + stride + q
        set i to i + 1
    }
    return acc
}
"#,
        );
        let (after, report) = optimized(&before);
        assert!(
            report.hoisted_insts >= 3,
            "expected loop-invariant constants and arithmetic to be hoisted, got {}:\n{}",
            report.hoisted_insts,
            format_ir(&after)
        );
        let func = &after.functions[0];
        let preheader = &func.blocks[0];
        assert!(
            preheader.insts.iter().any(|i| matches!(
                i,
                IrInst::BinOp {
                    op: IrBinOp::Mul,
                    ..
                }
            )),
            "expected invariant multiplication k * 3 hoisted into preheader:\n{}",
            format_ir(&after)
        );
        // Trapping division and its zero check must NEVER be hoisted out of the loop.
        assert!(
            preheader.insts.iter().all(|i| !matches!(
                i,
                IrInst::AssertNonZero { .. }
                    | IrInst::BinOp {
                        op: IrBinOp::Div | IrBinOp::Mod,
                        ..
                    }
            )),
            "division or check was unsafely hoisted into preheader:\n{}",
            format_ir(&after)
        );
        let loop_body_has_div = func.blocks[1..].iter().any(|b| {
            b.insts.iter().any(|i| {
                matches!(
                    i,
                    IrInst::BinOp {
                        op: IrBinOp::Div,
                        ..
                    }
                )
            })
        });
        let loop_body_has_check = func.blocks[1..]
            .iter()
            .any(|b| b.insts.iter().any(|i| matches!(i, IrInst::AssertNonZero { .. })));
        assert!(loop_body_has_div && loop_body_has_check);
        let loop_body_has_mul = func.blocks[1..].iter().any(|b| {
            b.insts.iter().any(|i| {
                matches!(
                    i,
                    IrInst::BinOp {
                        op: IrBinOp::Mul,
                        ..
                    }
                )
            })
        });
        assert!(
            !loop_body_has_mul,
            "invariant multiplication should no longer be inside the loop:\n{}",
            format_ir(&after)
        );
    }

    #[test]
    fn validates_translation_across_inlining_slot_promotion_and_algebraic_simplification() {
        let before = lower(
            r#"
pure function step(x: Integer, y: Integer) returns Integer {
    return x * 3 + y - 1
}
pure function clampNonNeg(x: Integer) returns Integer {
    if x < 0 {
        return 0
    }
    return x
}
pure function pipeline(a: Integer, b: Integer) returns Integer {
    let s = step(a + 0, b * 1)
    let c = clampNonNeg(s)
    return (c / 1) + (a - a)
}
"#,
        );
        let (mut after, report) = optimized(&before);
        assert!(report.functions_inlined >= 2);
        let pipeline = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("pipeline"))
            .unwrap();
        assert!(
            pipeline
                .blocks
                .iter()
                .all(|b| b.insts.iter().all(|i| !matches!(i, IrInst::Call { .. }))),
            "expected all helper calls inlined into pipeline:\n{}",
            format_ir(&after)
        );

        let results = validate_translation(&before, &after, SOLVER);
        for name in ["step", "clampNonNeg", "pipeline"] {
            assert_eq!(verdict(&results, name), &ProvedEquivalent, "{results:?}");
        }

        // Corrupt a constant in the optimized pipeline and confirm validation catches it.
        let pipeline_mut = after
            .functions
            .iter_mut()
            .find(|f| f.name.ends_with("pipeline"))
            .unwrap();
        let mut corrupted = false;
        for block in &mut pipeline_mut.blocks {
            for inst in &mut block.insts {
                if let IrInst::ConstInt { value, .. } = inst
                    && *value == 3
                {
                    *value = 4;
                    corrupted = true;
                }
            }
        }
        assert!(corrupted, "expected constant 3 from inlined step in pipeline");
        let corrupted_results = validate_translation(&before, &after, SOLVER);
        assert!(
            matches!(verdict(&corrupted_results, "pipeline"), Mismatch(_)),
            "expected Mismatch after corrupting inlined constant, got {corrupted_results:?}"
        );
    }

    #[test]
    fn gvn_cse_and_dse_reduce_redundant_work_and_pass_translation_validation() {
        let src = r#"
pure function dupWork(a: Integer, b: Integer) returns Integer {
    let x = a + b
    mutable tmp = a + 1
    set tmp to a + 2
    let y = b + a
    if a > 0 {
        return x + y + tmp + (a + b)
    }
    return x - y + tmp
}
"#;
        let before = lower(src);
        let mut after = before.clone();
        let report = optimize_program(&mut after, SOLVER);
        assert!(
            report.gvn_eliminated >= 2,
            "expected GVN/CSE to eliminate duplicate commutative (a+b) and (a+b)*3, got {report:?}"
        );
        let results = validate_translation(&before, &after, SOLVER);
        assert_eq!(verdict(&results, "dupWork"), &ProvedEquivalent, "{results:?}");
    }

    #[test]
    fn unrolls_multi_slot_and_mod_loops_with_exact_edge_cases() {
        let src = r#"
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

pure function sumMod(n: Integer) returns Integer {
    mutable acc = 0
    mutable i = 0
    while i < n {
        set acc to acc + (i % 7) + (i / 100)
        set i to i + 1
    }
    return acc
}

pure function mixMod(n: Integer) returns Integer {
    mutable acc = 1
    mutable i = 0
    while i < n {
        set acc to acc + ((acc + i) % 7)
        set i to i + 1
    }
    return acc
}

function main() {
    print("{spin(-2)}|{spin(0)}|{spin(1)}|{spin(3)}|{spin(4)}|{spin(5)}|{spin(17)}|{sumMod(0)}|{sumMod(3)}|{sumMod(4)}|{sumMod(1000)}|{mixMod(0)}|{mixMod(5)}|{mixMod(30)}")
}
"#;
        let before = lower(src);
        let mut after = before.clone();
        let report = optimize_program(&mut after, SOLVER);
        assert_eq!(
            report.affine_loops_accelerated, 1,
            "expected coupled affine spin loop to accelerate to O(log N), got {report:?}"
        );
        assert_eq!(
            report.qr_sums_reduced, 1,
            "expected sumMod to reduce to O(1) closed form, got {report:?}"
        );
        assert_eq!(
            report.loops_unrolled, 1,
            "expected mixMod to unroll 4x, got {report:?}"
        );
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let orig_out = run_native(&before);
            let opt_out = run_native(&after);
            assert!(orig_out.status.success());
            assert!(opt_out.status.success());
            assert_eq!(orig_out.stdout, opt_out.stdout);
        }
    }

    #[test]
    fn tail_calls_to_loops_and_accelerates_countdown_tail_sum() {
        let src = r#"
pure function tailSum(n: Integer, acc: Integer) returns Integer {
    if n <= 0 {
        return acc
    }
    return tailSum(n - 1, acc + n)
}

function main() {
    print("{tailSum(-5, 7)}|{tailSum(0, 42)}|{tailSum(10, 0)}|{tailSum(1000000, 0)}")
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert_eq!(
            report.tail_calls_looped, 1,
            "expected tailSum self-tail-call to convert into a loop, got {report:?}"
        );
        assert_eq!(
            report.affine_loops_accelerated, 1,
            "expected countdown tailSum loop to accelerate to O(log N), got {report:?}\n{}",
            format_ir(&after)
        );
        let tail_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("tailSum"))
            .unwrap();
        assert!(
            tail_fn
                .blocks
                .iter()
                .all(|b| b.insts.iter().all(|i| !matches!(i, IrInst::Call { .. }))),
            "expected zero Call instructions in tailSum after TCO:\n{}",
            format_ir(&after)
        );
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let opt_out = run_native(&after);
            assert!(opt_out.status.success(), "{opt_out:?}");
            assert_eq!(
                String::from_utf8_lossy(&opt_out.stdout),
                "7|42|55|500000500000\n"
            );
        }
    }

    #[test]
    fn scalar_replace_lists_eliminates_non_escaping_temp_lists() {
        let src = r#"
pure function listSroa(x: Integer) returns Integer {
    let tmp = [x, x + 1, x + 2]
    let a = tmp[0] or default 0
    let b = tmp[1] or default 0
    let c = tmp[2] or default 0
    let oob = tmp[5] or default 99
    return a + b + c + oob + (size of tmp)
}

pure function loopListSroa(n: Integer) returns Integer {
    mutable acc = 0
    mutable i = 0
    while i < n {
        let triple = [i, i + 1, i + 2]
        let a = triple[0] or default 0
        let b = triple[1] or default 0
        let c = triple[2] or default 0
        set acc to acc + a + b + c
        set i to i + 1
    }
    return acc
}

function main() {
    print("{listSroa(10)}|{loopListSroa(10)}")
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert!(
            report.lists_scalar_replaced >= 2,
            "expected both non-escaping lists to be scalar replaced, got {report:?}"
        );
        for name in ["listSroa", "loopListSroa"] {
            let f = after
                .functions
                .iter()
                .find(|f| f.name.ends_with(name))
                .unwrap();
            let list_new_count: usize = f
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter(|i| matches!(i, IrInst::ListNew { .. }))
                .count();
            assert_eq!(
                list_new_count,
                0,
                "expected 0 ListNew instructions in {name}:\n{}",
                format_ir(&after)
            );
        }
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let orig_out = run_native(&before);
            let opt_out = run_native(&after);
            assert!(orig_out.status.success(), "{orig_out:?}");
            assert!(opt_out.status.success(), "{opt_out:?}");
            assert_eq!(orig_out.stdout, opt_out.stdout);
            assert_eq!(String::from_utf8_lossy(&opt_out.stdout), "135|165\n");
        }
    }

    #[test]
    fn if_convert_diamonds_emits_branchless_select_and_passes_translation_validation() {
        let src = r#"
pure function collatzStep(seed: Integer) returns Integer {
    mutable x = seed
    if (x % 2) == 0 {
        set x to x / 2 + 17
    } else {
        set x to x * 3 + 5
    }
    return x
}

pure function collatzLoop(seed: Integer, steps: Integer) returns Integer {
    mutable x = seed
    mutable i = 0
    while i < steps {
        if (x % 2) == 0 {
            set x to x / 2 + 17
        } else {
            set x to x * 3 + 5
        }
        set i to i + 1
    }
    return x
}

function main() {
    print("{collatzStep(10)}|{collatzStep(11)}|{collatzStep(-4)}|{collatzLoop(7, 25)}")
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert!(
            report.diamonds_if_converted >= 2,
            "expected both diamonds to if-convert, got {report:?}\n{}",
            format_ir(&after)
        );
        let step_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("collatzStep"))
            .unwrap();
        let step_branches = step_fn
            .blocks
            .iter()
            .filter(|b| matches!(b.term, IrTerminator::Branch { .. }))
            .count();
        let step_selects: usize = step_fn
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter(|i| matches!(i, IrInst::Select { .. }))
            .count();
        assert_eq!(
            step_branches,
            0,
            "expected 0 branches in collatzStep:\n{}",
            format_ir(&after)
        );
        assert_eq!(
            step_selects,
            1,
            "expected 1 Select in collatzStep:\n{}",
            format_ir(&after)
        );

        let results = validate_translation(&before, &after, SOLVER);
        assert_eq!(
            verdict(&results, "collatzStep"),
            &ProvedEquivalent,
            "expected dvc4 Alive2 to prove branchless Select equivalent: {results:?}"
        );

        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let orig_out = run_native(&before);
            let opt_out = run_native(&after);
            assert!(orig_out.status.success(), "{orig_out:?}");
            assert!(opt_out.status.success(), "{opt_out:?}");
            assert_eq!(orig_out.stdout, opt_out.stdout);
        }
    }

    #[test]
    fn reduce_quotient_remainder_sums_matches_bruteforce_and_fallback() {
        let src = r#"
pure function sumQR(start: Integer, end: Integer) returns Integer {
    mutable acc = 0
    mutable i = start
    while i < end {
        set acc to acc + (i % 97) + (i / 13)
        set i to i + 1
    }
    return acc
}

function main() {
    print("{sumQR(0, 0)}|{sumQR(0, 1)}|{sumQR(0, 97)}|{sumQR(5, 1000)}|{sumQR(0, 20000000)}|{sumQR(-50, 50)}")
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert_eq!(
            report.qr_sums_reduced, 1,
            "expected sumQR to reduce to O(1) closed form, got {report:?}\n{}",
            format_ir(&after)
        );

        let brute = |a: i64, b: i64| -> i64 {
            let mut acc = 0i64;
            let mut i = a;
            while i < b {
                acc = acc.wrapping_add(i % 97).wrapping_add(i / 13);
                i += 1;
            }
            acc
        };
        let expected = format!(
            "{}|{}|{}|{}|{}|{}\n",
            brute(0, 0),
            brute(0, 1),
            brute(0, 97),
            brute(5, 1000),
            brute(0, 20_000_000),
            brute(-50, 50)
        );
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let opt_out = run_native(&after);
            assert!(opt_out.status.success(), "{opt_out:?}");
            assert_eq!(String::from_utf8_lossy(&opt_out.stdout), expected);
        }
    }

    #[test]
    fn recognize_list_sum_simd_converts_int_and_float_foreach_loops() {
        let src = r#"
pure function sumInts(xs: List of Integer) returns Integer {
    mutable acc = 0
    for each x in xs {
        set acc to acc + x
    }
    return acc
}

pure function sumFloats(xs: List of Decimal) returns Decimal {
    mutable acc = 0.0
    for each x in xs {
        set acc to acc + x
    }
    return acc
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert_eq!(
            report.list_sums_vectorized, 2,
            "expected both int and float list sum loops to vectorize, got {report:?}\n{}",
            format_ir(&after)
        );

        let int_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("sumInts"))
            .unwrap();
        assert!(
            int_fn.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(
                i,
                IrInst::ListSum {
                    is_float: false,
                    ..
                }
            )),
            "expected ListSum(is_float=false) in sumInts:\n{}",
            format_ir(&after)
        );
        assert!(
            int_fn
                .blocks
                .iter()
                .all(|b| !matches!(b.term, IrTerminator::Branch { .. })),
            "expected loop branch eliminated in sumInts:\n{}",
            format_ir(&after)
        );

        let float_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("sumFloats"))
            .unwrap();
        assert!(
            float_fn
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i, IrInst::ListSum { is_float: true, .. })),
            "expected ListSum(is_float=true) in sumFloats:\n{}",
            format_ir(&after)
        );
    }

    #[test]
    fn float_safety_guards_keep_integer_algebra_off_float_operands() {
        let src = r#"
pure function floatSubSelf(x: Decimal) returns Decimal {
    return x - x
}
pure function floatEqSelf(x: Decimal) returns Boolean {
    return x == x
}
pure function floatAddZero(x: Decimal) returns Decimal {
    return x + 0.0
}
pure function floatMulZero(x: Decimal) returns Decimal {
    return x * 0.0
}
pure function floatDoubleNeg(x: Decimal) returns Decimal {
    return -(-x)
}
"#;
        let before = lower(src);
        let (after, _) = optimized(&before);

        for name in ["floatSubSelf", "floatEqSelf", "floatAddZero", "floatMulZero"] {
            let f = after
                .functions
                .iter()
                .find(|f| f.name.ends_with(name))
                .unwrap();
            assert!(
                f.blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .any(|i| matches!(i, IrInst::BinOp { .. })),
                "float BinOp in {name} must NOT be folded/simplified by integer algebra:\n{}",
                format_ir(&after)
            );
        }
        let fneg = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("floatDoubleNeg"))
            .unwrap();
        let neg_count = fneg
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter(|i| matches!(i, IrInst::UnaryOp { op: IrUnaryOp::Neg, .. }))
            .count();
        assert_eq!(
            neg_count,
            2,
            "float double-negation must remain untouched by integer unary simplification:\n{}",
            format_ir(&after)
        );
    }

    #[test]
    fn loop_rotation_eliminates_backedge_jmp_and_preserves_zero_trip_and_float_parity() {
        let src = r#"
function floatMix(n: Integer) returns Decimal {
    mutable x: Decimal = 0.5
    mutable acc: Decimal = 0.0
    mutable i = 0
    while i < n {
        if x < 1.0 {
            set x to (x + 0.75) * 0.75
        } else {
            set x to (x - 0.5) * 0.875
        }
        set acc to acc + x
        set i to i + 1
    }
    return acc
}

function branchy(n: Integer) returns Integer {
    mutable x = 27
    mutable acc = 0
    mutable i = 0
    while i < n {
        if (x % 2) == 0 {
            set x to (x / 2) + 17
        } else {
            set x to (x * 3) + 5
        }
        if x > 1000000 {
            set x to x - 999983
        }
        set acc to acc + x
        set i to i + 1
    }
    return acc
}

function main() {
    print("{floatMix(0)}|{floatMix(1)}|{floatMix(17)}|{branchy(0)}|{branchy(1)}|{branchy(200)}")
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert!(
            report.loops_rotated >= 2,
            "expected loop rotation on floatMix and branchy, got {report:?}\n{}",
            format_ir(&after)
        );
        // Verify chained rare threshold guard `x > 1000000` in branchy stays a conditional branch
        // rather than lengthening the Select recurrence chain, while the parity diamond uses Select.
        let branchy_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("branchy"))
            .unwrap();
        let branchy_selects = branchy_fn
            .blocks
            .iter()
            .filter(|b| !b.label.starts_with("cyc_"))
            .flat_map(|b| &b.insts)
            .filter(|i| matches!(i, IrInst::Select { .. }))
            .count();
        assert_eq!(
            branchy_selects,
            1,
            "expected 1 Select (parity diamond) and 1 predicted rare guard in branchy:\n{}",
            format_ir(&after)
        );
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let orig_out = run_native(&before);
            let opt_out = run_native(&after);
            assert!(orig_out.status.success());
            assert!(opt_out.status.success());
            assert_eq!(
                String::from_utf8_lossy(&orig_out.stdout),
                String::from_utf8_lossy(&opt_out.stdout),
                "rotated/unrolled loop output diverged from unoptimized baseline"
            );
        }
    }

    #[test]
    fn if_convert_skips_speculative_non_pow2_mod_in_arm() {
        let src = r#"
function collatzMod(n: Integer) returns Integer {
    mutable x = 123456789
    mutable i = 0
    while i < n {
        if (x % 2) == 0 {
            set x to x / 2
        } else {
            set x to ((x * 3) + 1) % 1000003
        }
        set i to i + 1
    }
    return x
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert_eq!(
            report.diamonds_if_converted,
            0,
            "non-power-of-two mod inside arm must not be speculatively if-converted:\n{}",
            format_ir(&after)
        );
    }

    #[test]
    fn if_convert_keeps_heavy_dual_arm_float_branched_and_flattens_lightweight_float() {
        let src = r#"
function heavyFloat(n: Integer) returns Decimal {
    mutable x: Decimal = 0.5
    mutable acc: Decimal = 0.0
    mutable i = 0
    while i < n {
        if x < 1.0 {
            set x to (x + 0.75) * 0.75
        } else {
            set x to (x - 0.5) * 0.875
        }
        set acc to acc + x
        set i to i + 1
    }
    return acc
}

function lightFloat(n: Integer) returns Decimal {
    mutable x: Decimal = 0.5
    mutable acc: Decimal = 0.0
    mutable i = 0
    while i < n {
        if x < 1.0 {
            set x to x + 0.75
        } else {
            set x to x - 0.5
        }
        set acc to acc + x
        set i to i + 1
    }
    return acc
}

function main() {
    print("{heavyFloat(17)}|{lightFloat(17)}")
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        let heavy_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("heavyFloat"))
            .unwrap();
        let light_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("lightFloat"))
            .unwrap();
        let count_body_selects = |f: &IrFunction| -> usize {
            f.blocks
                .iter()
                .filter(|b| !b.label.starts_with("fcyc_"))
                .flat_map(|b| &b.insts)
                .filter(|i| matches!(i, IrInst::Select { .. }))
                .count()
        };
        let count_float_selects = |f: &IrFunction| -> usize {
            f.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter(|i| {
                    matches!(i, IrInst::Select { dst, .. }
                        if f.vreg_types.get(dst.0 as usize) == Some(&IrType::Float))
                })
                .count()
        };
        assert_eq!(
            count_body_selects(heavy_fn),
            0,
            "heavy dual-arm FP diamond must stay branched:\n{}",
            format_ir(&after)
        );
        assert_eq!(
            count_float_selects(heavy_fn),
            0,
            "heavy dual-arm FP diamond must have zero float Selects:\n{}",
            format_ir(&after)
        );
        assert!(
            count_body_selects(light_fn) >= 1 && count_float_selects(light_fn) >= 1,
            "lightweight single-op FP diamond must still if-convert to Select:\n{}",
            format_ir(&after)
        );
        assert!(
            report.loops_rotated >= 2,
            "both heavyFloat and lightFloat loops must rotate, got {report:?}"
        );
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let orig_out = run_native(&before);
            let opt_out = run_native(&after);
            assert!(orig_out.status.success());
            assert!(opt_out.status.success());
            assert_eq!(
                String::from_utf8_lossy(&orig_out.stdout),
                String::from_utf8_lossy(&opt_out.stdout)
            );
        }
    }

    #[test]
    fn constant_folds_closed_form_affine_loops_at_compile_time() {
        let src = r#"
function spinConst() returns Integer {
    mutable a = 1
    mutable b = 3
    mutable i = 0
    while i < 200000000 {
        set a to a + b
        set b to b + 1
        set i to i + 1
    }
    return a
}

function stepConst() returns Integer {
    mutable x = 0
    mutable i = 0
    while i < 50000000 {
        set x to x + 3
        set i to i + 1
    }
    return x
}

function main() {
    print("{spinConst()}|{stepConst()}")
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert!(
            report.affine_loops_accelerated >= 1
                && report.affine_loops_accelerated + report.qr_sums_reduced >= 2,
            "expected constant affine/qr loops to fold, got {report:?}"
        );
        let spin_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("spinConst"))
            .unwrap();
        let step_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("stepConst"))
            .unwrap();
        assert_eq!(
            spin_fn.blocks.len(),
            1,
            "spinConst must fold into a single basic block:\n{}",
            format_ir(&after)
        );
        assert_eq!(
            step_fn.blocks.len(),
            1,
            "stepConst must fold into a single basic block:\n{}",
            format_ir(&after)
        );
        assert!(
            spin_fn.blocks[0]
                .insts
                .iter()
                .any(|i| matches!(i, IrInst::ConstInt { value: 20000000500000001, .. })),
            "spinConst missing exact folded constant:\n{}",
            format_ir(&after)
        );
        assert!(
            step_fn.blocks[0]
                .insts
                .iter()
                .any(|i| matches!(i, IrInst::ConstInt { value: 150000000, .. })),
            "stepConst missing exact folded constant:\n{}",
            format_ir(&after)
        );
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let opt_out = run_native(&after);
            assert!(opt_out.status.success());
            assert_eq!(
                String::from_utf8_lossy(&opt_out.stdout),
                "20000000500000001|150000000\n"
            );
        }
    }

    #[test]
    fn post_acceleration_inlining_constant_folds_sum_pairs_and_tail_sum() {
        let src = r#"
record Pair {
    a: Integer,
    b: Integer
}

pure function sumPairs(n: Integer) returns Integer
    budget max allocs 0
{
    mutable acc = 0
    mutable i = 0
    while i < n {
        let p = Pair { a: i, b: i + 1 }
        set acc to acc + p.a + p.b
        set i to i + 1
    }
    return acc
}

pure function tailSum(n: Integer, acc: Integer) returns Integer
    require n is at least 0
    decreases n
    budget max stack 1
{
    if n <= 0 {
        return acc
    }
    return tailSum(n - 1, acc + n)
}

function main() {
    print("{sumPairs(2000000)}|{tailSum(1000000, 0)}")
}
"#;
        let before = lower(src);
        let (after, _report) = optimized(&before);
        let main_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("main"))
            .unwrap();
        assert_eq!(
            main_fn.blocks.len(),
            1,
            "main must collapse to one basic block after post-acceleration inlining:\n{}",
            format_ir(&after)
        );
        assert!(
            main_fn.blocks[0].insts.iter().any(|i| match *i {
                IrInst::ConstInt {
                    value: 4_000_000_000_000,
                    ..
                } => true,
                IrInst::ConstStr { str_id, .. } => {
                    after.strings[str_id as usize].contains("4000000000000")
                }
                _ => false,
            }),
            "main missing folded sumPairs(2000000) constant:\n{}",
            format_ir(&after)
        );
        assert!(
            main_fn.blocks[0].insts.iter().any(|i| match *i {
                IrInst::ConstInt {
                    value: 500_000_500_000,
                    ..
                } => true,
                IrInst::ConstStr { str_id, .. } => {
                    after.strings[str_id as usize].contains("500000500000")
                }
                _ => false,
            }),
            "main missing folded tailSum(1000000, 0) constant:\n{}",
            format_ir(&after)
        );
        assert!(
            !main_fn
                .blocks[0]
                .insts
                .iter()
                .any(|i| matches!(i, IrInst::IntToStr { .. } | IrInst::StrConcat { .. })),
            "constant main output should fold all IntToStr and StrConcat:\n{}",
            format_ir(&after)
        );
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let opt_out = run_native(&after);
            assert!(opt_out.status.success());
            assert_eq!(
                String::from_utf8_lossy(&opt_out.stdout),
                "4000000000000|500000500000\n"
            );
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn run_native(program: &IrProgram) -> std::process::Output {
        use crate::backend::{elf::emit_elf64, x86_64::compile_x86_64};
        use std::io::Write;
        use std::os::unix::fs::PermissionsExt;
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let image = emit_elf64(&compile_x86_64(program).unwrap(), None);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("clarity-opt-{}-{}", std::process::id(), id));
        let mut file = std::fs::File::create_new(&path).unwrap();
        file.write_all(&image).unwrap();
        file.set_permissions(std::fs::Permissions::from_mode(0o700))
            .unwrap();
        drop(file);
        let mut output = None;
        for attempt in 0..8 {
            match std::process::Command::new(&path).output() {
                Ok(out) => {
                    output = Some(out);
                    break;
                }
                Err(e) if e.raw_os_error() == Some(26) && attempt + 1 < 8 => {
                    std::thread::sleep(std::time::Duration::from_millis(2));
                }
                Err(e) => panic!("failed to execute temp binary {}: {e}", path.display()),
            }
        }
        let _ = std::fs::remove_file(&path);
        output.unwrap()
    }

    /// Strict bit-exact differential IR interpreter for validating loop and list passes
    /// where SMT translation validation returns `Skipped("loop")`.
    fn interp_ir_fn(program: &IrProgram, fn_suffix: &str, args: &[u64]) -> u64 {
        let f = program
            .functions
            .iter()
            .find(|f| f.name == fn_suffix || f.name.ends_with(&format!("::{fn_suffix}")))
            .unwrap_or_else(|| panic!("missing function {fn_suffix}"));
        let mut lists: Vec<Vec<u64>> = Vec::new();
        let mut records: Vec<Vec<u64>> = Vec::new();
        let mut strings: Vec<String> = program.strings.clone();
        let mut caps: Vec<Vec<(FuncId, Vec<u64>)>> = Vec::new();
        let mut word_maps: Vec<HashMap<u64, u64>> = Vec::new();
        let mut str_maps: Vec<HashMap<String, u64>> = Vec::new();
        let mut steps = 0usize;
        interp_ir_call(
            program,
            f.id,
            args,
            &mut lists,
            &mut records,
            &mut strings,
            &mut caps,
            &mut word_maps,
            &mut str_maps,
            &mut steps,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn interp_ir_call(
        program: &IrProgram,
        func_id: FuncId,
        args: &[u64],
        lists: &mut Vec<Vec<u64>>,
        records: &mut Vec<Vec<u64>>,
        strings: &mut Vec<String>,
        caps: &mut Vec<Vec<(FuncId, Vec<u64>)>>,
        word_maps: &mut Vec<HashMap<u64, u64>>,
        str_maps: &mut Vec<HashMap<String, u64>>,
        steps: &mut usize,
    ) -> u64 {
        let f = &program.functions[func_id.0 as usize];
        let blocks: HashMap<BlockId, &IrBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
        let mut vregs: Vec<u64> = vec![0; f.vreg_types.len()];
        let mut slots: Vec<u64> = vec![0; f.slots.len()];
        for (&pv, &arg) in f.param_vregs.iter().zip(args) {
            vregs[pv.0 as usize] = arg;
        }
        let mut cur = BlockId(0);
        loop {
            *steps += 1;
            assert!(
                *steps < 4_000_000,
                "IR interpreter exceeded step limit in {}",
                f.name
            );
            let blk = blocks[&cur];
            for inst in &blk.insts {
                match inst {
                    IrInst::Nop => {}
                    IrInst::ConstInt { dst, value } => vregs[dst.0 as usize] = *value as u64,
                    IrInst::ConstFloat { dst, bits } => vregs[dst.0 as usize] = *bits,
                    IrInst::ConstBool { dst, value } => vregs[dst.0 as usize] = u64::from(*value),
                    IrInst::ConstStr { dst, str_id } => vregs[dst.0 as usize] = u64::from(*str_id),
                    IrInst::Copy { dst, src }
                    | IrInst::BitcastFloatToInt { dst, src }
                    | IrInst::BitcastIntToFloat { dst, src } => {
                        vregs[dst.0 as usize] = vregs[src.0 as usize];
                    }
                    IrInst::Select {
                        dst,
                        cond,
                        then_val,
                        else_val,
                    } => {
                        vregs[dst.0 as usize] = if vregs[cond.0 as usize] != 0 {
                            vregs[then_val.0 as usize]
                        } else {
                            vregs[else_val.0 as usize]
                        };
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        vregs[dst.0 as usize] = slots[slot.0 as usize];
                    }
                    IrInst::StoreSlot { slot, val } => {
                        slots[slot.0 as usize] = vregs[val.0 as usize];
                    }
                    IrInst::UnaryOp { dst, op, src } => {
                        let v = vregs[src.0 as usize];
                        let ty = f.vreg_types[src.0 as usize];
                        vregs[dst.0 as usize] = match op {
                            IrUnaryOp::Neg if ty == IrType::Float => v ^ (1u64 << 63),
                            IrUnaryOp::Neg => (v as i64).wrapping_neg() as u64,
                            IrUnaryOp::Not => u64::from(v == 0),
                        };
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        let a = vregs[lhs.0 as usize];
                        let b = vregs[rhs.0 as usize];
                        let ty = f.vreg_types[lhs.0 as usize];
                        vregs[dst.0 as usize] = if ty == IrType::Str {
                            let sa = &strings[a as usize];
                            let sb = &strings[b as usize];
                            match op {
                                IrBinOp::Eq => u64::from(sa == sb),
                                IrBinOp::Neq => u64::from(sa != sb),
                                _ => panic!("unsupported str binop {op:?}"),
                            }
                        } else if ty == IrType::Float {
                            let fa = f64::from_bits(a);
                            let fb = f64::from_bits(b);
                            match op {
                                IrBinOp::Add => (fa + fb).to_bits(),
                                IrBinOp::Sub => (fa - fb).to_bits(),
                                IrBinOp::Mul => (fa * fb).to_bits(),
                                IrBinOp::Div => (fa / fb).to_bits(),
                                IrBinOp::Eq => u64::from(fa == fb),
                                IrBinOp::Neq => u64::from(fa != fb),
                                IrBinOp::Lt => u64::from(fa < fb),
                                IrBinOp::Lte => u64::from(fa <= fb),
                                IrBinOp::Gt => u64::from(fa > fb),
                                IrBinOp::Gte => u64::from(fa >= fb),
                                _ => panic!("unsupported float binop {op:?}"),
                            }
                        } else {
                            let ia = a as i64;
                            let ib = b as i64;
                            match op {
                                IrBinOp::Add => ia.wrapping_add(ib) as u64,
                                IrBinOp::Sub => ia.wrapping_sub(ib) as u64,
                                IrBinOp::Mul => ia.wrapping_mul(ib) as u64,
                                IrBinOp::Div => ia.checked_div(ib).expect("div trap") as u64,
                                IrBinOp::Mod => ia.wrapping_rem(ib) as u64,
                                IrBinOp::Eq => u64::from(ia == ib),
                                IrBinOp::Neq => u64::from(ia != ib),
                                IrBinOp::Lt => u64::from(ia < ib),
                                IrBinOp::Lte => u64::from(ia <= ib),
                                IrBinOp::Gt => u64::from(ia > ib),
                                IrBinOp::Gte => u64::from(ia >= ib),
                                IrBinOp::And => u64::from(a != 0 && b != 0),
                                IrBinOp::Or => u64::from(a != 0 || b != 0),
                            }
                        };
                    }
                    IrInst::Clamp {
                        dst,
                        val,
                        low,
                        high,
                    } => {
                        let v = vregs[val.0 as usize] as i64;
                        let lo = vregs[low.0 as usize] as i64;
                        let hi = vregs[high.0 as usize] as i64;
                        vregs[dst.0 as usize] = v.clamp(lo, hi) as u64;
                    }
                    IrInst::IntToStr { dst, val } => {
                        let s = (vregs[val.0 as usize] as i64).to_string();
                        let id = strings.len() as u64;
                        strings.push(s);
                        vregs[dst.0 as usize] = id;
                    }
                    IrInst::BoolToStr { dst, val } => {
                        let s = if vregs[val.0 as usize] != 0 {
                            "true"
                        } else {
                            "false"
                        };
                        let id = strings.len() as u64;
                        strings.push(s.to_string());
                        vregs[dst.0 as usize] = id;
                    }
                    IrInst::StrConcat { dst, lhs, rhs } => {
                        let mut s = strings[vregs[lhs.0 as usize] as usize].clone();
                        s.push_str(&strings[vregs[rhs.0 as usize] as usize]);
                        let id = strings.len() as u64;
                        strings.push(s);
                        vregs[dst.0 as usize] = id;
                    }
                    IrInst::StrContains {
                        dst,
                        haystack,
                        needle,
                    } => {
                        let h = &strings[vregs[haystack.0 as usize] as usize];
                        let n = &strings[vregs[needle.0 as usize] as usize];
                        vregs[dst.0 as usize] = u64::from(h.contains(n.as_str()));
                    }
                    IrInst::AllocRecord { dst, fields } => {
                        let id = records.len() as u64;
                        records.push(fields.iter().map(|r| vregs[r.0 as usize]).collect());
                        vregs[dst.0 as usize] = id;
                    }
                    IrInst::LoadField {
                        dst,
                        ptr,
                        field_idx,
                    } => {
                        let id = vregs[ptr.0 as usize] as usize;
                        vregs[dst.0 as usize] = records[id][*field_idx as usize];
                    }
                    IrInst::ListNew { dst, elems } => {
                        let id = lists.len() as u64;
                        lists.push(elems.iter().map(|e| vregs[e.0 as usize]).collect());
                        vregs[dst.0 as usize] = id;
                    }
                    IrInst::ListAppend { list, val } => {
                        let id = vregs[list.0 as usize] as usize;
                        lists[id].push(vregs[val.0 as usize]);
                    }
                    IrInst::ListLen { dst, list } => {
                        let id = vregs[list.0 as usize] as usize;
                        vregs[dst.0 as usize] = lists[id].len() as u64;
                    }
                    IrInst::ListGetOrDefault {
                        dst,
                        list,
                        idx,
                        default,
                    } => {
                        let id = vregs[list.0 as usize] as usize;
                        let i = vregs[idx.0 as usize] as i64;
                        vregs[dst.0 as usize] = if i >= 0 && (i as usize) < lists[id].len() {
                            lists[id][i as usize]
                        } else {
                            vregs[default.0 as usize]
                        };
                    }
                    IrInst::ListGet { dst, list, idx } => {
                        let id = vregs[list.0 as usize] as usize;
                        let i = vregs[idx.0 as usize] as i64;
                        assert!(
                            i >= 0 && (i as usize) < lists[id].len(),
                            "ListGet precondition violated: idx={i}, len={}",
                            lists[id].len()
                        );
                        vregs[dst.0 as usize] = lists[id][i as usize];
                    }
                    IrInst::ListSet { list, idx, val } => {
                        let id = vregs[list.0 as usize] as usize;
                        let i = vregs[idx.0 as usize] as i64;
                        assert!(
                            i >= 0 && (i as usize) < lists[id].len(),
                            "ListSet precondition violated: idx={i}, len={}",
                            lists[id].len()
                        );
                        lists[id][i as usize] = vregs[val.0 as usize];
                    }
                    IrInst::ListTake { dst, list, count } => {
                        let id = vregs[list.0 as usize] as usize;
                        let n = (vregs[count.0 as usize] as i64).max(0) as usize;
                        let taken: Vec<u64> = lists[id].iter().take(n).copied().collect();
                        let new_id = lists.len() as u64;
                        lists.push(taken);
                        vregs[dst.0 as usize] = new_id;
                    }
                    IrInst::ListSum {
                        dst,
                        list,
                        is_float,
                        ..
                    } => {
                        let id = vregs[list.0 as usize] as usize;
                        vregs[dst.0 as usize] = if *is_float {
                            let mut s = 0.0f64;
                            for &bits in &lists[id] {
                                s += f64::from_bits(bits);
                            }
                            s.to_bits()
                        } else {
                            let mut s = 0i64;
                            for &v in &lists[id] {
                                s = s.wrapping_add(v as i64);
                            }
                            s as u64
                        };
                    }
                    IrInst::ListDot {
                        dst,
                        lhs,
                        rhs,
                        len,
                        is_float,
                        ..
                    } => {
                        let la = &lists[vregs[lhs.0 as usize] as usize];
                        let lb = &lists[vregs[rhs.0 as usize] as usize];
                        let n = ((vregs[len.0 as usize] as i64).max(0) as usize)
                            .min(la.len())
                            .min(lb.len());
                        vregs[dst.0 as usize] = if *is_float {
                            let mut s = 0.0f64;
                            for j in 0..n {
                                s += f64::from_bits(la[j]) * f64::from_bits(lb[j]);
                            }
                            s.to_bits()
                        } else {
                            let mut s = 0i64;
                            for j in 0..n {
                                s = s.wrapping_add((la[j] as i64).wrapping_mul(lb[j] as i64));
                            }
                            s as u64
                        };
                    }
                    IrInst::ListWeightedSum { dst, terms, len } => {
                        let mut n = (vregs[len.0 as usize] as i64).max(0) as usize;
                        for &(l, _) in terms {
                            n = n.min(lists[vregs[l.0 as usize] as usize].len());
                        }
                        let mut total = 0i64;
                        if !terms.is_empty() && n > 0 {
                            for &(l, w) in terms {
                                let arr = &lists[vregs[l.0 as usize] as usize];
                                let mut s = 0i64;
                                for &v in &arr[..n] {
                                    s = s.wrapping_add(v as i64);
                                }
                                total = total.wrapping_add(w.wrapping_mul(s));
                            }
                        }
                        vregs[dst.0 as usize] = total as u64;
                    }
                    IrInst::MatMulSum {
                        dst,
                        a,
                        b,
                        rows,
                        inner,
                        cols,
                    } => {
                        let r = vregs[rows.0 as usize] as i64;
                        let k = vregs[inner.0 as usize] as i64;
                        let c = vregs[cols.0 as usize] as i64;
                        let la = &lists[vregs[a.0 as usize] as usize];
                        let lb = &lists[vregs[b.0 as usize] as usize];
                        let mut total = 0.0f64;
                        if r > 0 && k > 0 && c > 0 {
                            let (ru, ku, cu) = (r as usize, k as usize, c as usize);
                            if la.len() >= ru.saturating_mul(ku)
                                && lb.len() >= ku.saturating_mul(cu)
                            {
                                for i in 0..ru {
                                    for j in 0..cu {
                                        let mut s = 0.0f64;
                                        for kk in 0..ku {
                                            s += f64::from_bits(la[i * ku + kk])
                                                * f64::from_bits(lb[kk * cu + j]);
                                        }
                                        total += s;
                                    }
                                }
                            }
                        }
                        vregs[dst.0 as usize] = total.to_bits();
                    }
                    IrInst::SimdFloatBatch {
                        dst,
                        chains,
                        steps: step_v,
                        inputs,
                        num_regs,
                        init_ops,
                        body_ops,
                        result_reg,
                    } => {
                        let ch = (vregs[chains.0 as usize] as i64).max(0) as usize;
                        let st = (vregs[step_v.0 as usize] as i64).max(0) as usize;
                        let eval_ops = |ops: &[crate::ir::SimdFloatOp], regs: &mut [f64]| {
                            for op in ops {
                                match *op {
                                    crate::ir::SimdFloatOp::Const { dst, bits } => {
                                        regs[dst as usize] = f64::from_bits(bits);
                                    }
                                    crate::ir::SimdFloatOp::Copy { dst, src } => {
                                        regs[dst as usize] = regs[src as usize];
                                    }
                                    crate::ir::SimdFloatOp::Add { dst, lhs, rhs } => {
                                        regs[dst as usize] = regs[lhs as usize] + regs[rhs as usize];
                                    }
                                    crate::ir::SimdFloatOp::Sub { dst, lhs, rhs } => {
                                        regs[dst as usize] = regs[lhs as usize] - regs[rhs as usize];
                                    }
                                    crate::ir::SimdFloatOp::Mul { dst, lhs, rhs } => {
                                        regs[dst as usize] = regs[lhs as usize] * regs[rhs as usize];
                                    }
                                    crate::ir::SimdFloatOp::Div { dst, lhs, rhs } => {
                                        regs[dst as usize] = regs[lhs as usize] / regs[rhs as usize];
                                    }
                                    crate::ir::SimdFloatOp::Neg { dst, src } => {
                                        regs[dst as usize] = -regs[src as usize];
                                    }
                                    crate::ir::SimdFloatOp::SelectCmp {
                                        dst,
                                        cmp,
                                        lhs,
                                        rhs,
                                        then_v,
                                        else_v,
                                    } => {
                                        let a = regs[lhs as usize];
                                        let b = regs[rhs as usize];
                                        let cond = match cmp {
                                            0 => a < b,
                                            1 => a <= b,
                                            2 => a > b,
                                            3 => a >= b,
                                            4 => a == b,
                                            _ => a != b,
                                        };
                                        regs[dst as usize] = if cond {
                                            regs[then_v as usize]
                                        } else {
                                            regs[else_v as usize]
                                        };
                                    }
                                }
                            }
                        };
                        let mut total = 0.0f64;
                        let mut regs = vec![0.0f64; (*num_regs as usize).max(16)];
                        for c in 0..ch {
                            regs.fill(0.0);
                            regs[0] = c as f64;
                            for (k, inp) in inputs.iter().enumerate() {
                                regs[1 + k] = f64::from_bits(vregs[inp.0 as usize]);
                            }
                            eval_ops(init_ops, &mut regs);
                            for _ in 0..st {
                                eval_ops(body_ops, &mut regs);
                            }
                            total += regs[*result_reg as usize];
                        }
                        vregs[dst.0 as usize] = total.to_bits();
                    }
                    IrInst::CoupledModSum {
                        dst,
                        modulus,
                        steps: step_v,
                        lanes,
                    } => {
                        let n = (vregs[step_v.0 as usize] as i64).max(0);
                        let mut s: Vec<i64> = lanes
                            .iter()
                            .map(|l| vregs[l.init.0 as usize] as i64)
                            .collect();
                        let mut acc = 0i64;
                        for _ in 0..n {
                            let old = s.clone();
                            for (i, lane) in lanes.iter().enumerate() {
                                let mut t = old[i].wrapping_mul(lane.mul).wrapping_add(lane.add);
                                if let Some((oi, oc, is_new)) = lane.other {
                                    let ov = if is_new {
                                        s[oi as usize]
                                    } else {
                                        old[oi as usize]
                                    };
                                    t = t.wrapping_add(ov.wrapping_mul(oc));
                                }
                                s[i] = t.wrapping_rem(*modulus);
                                acc = acc.wrapping_add(s[i].wrapping_mul(lane.acc_weight));
                            }
                        }
                        vregs[dst.0 as usize] = acc as u64;
                    }
                    IrInst::MapNew { dst, key_is_str } => {
                        let id = if *key_is_str {
                            let i = str_maps.len() as u64;
                            str_maps.push(HashMap::new());
                            i
                        } else {
                            let i = word_maps.len() as u64;
                            word_maps.push(HashMap::new());
                            i
                        };
                        vregs[dst.0 as usize] = id;
                    }
                    IrInst::MapSet {
                        map,
                        key,
                        val,
                        key_is_str,
                    } => {
                        let id = vregs[map.0 as usize] as usize;
                        let v = vregs[val.0 as usize];
                        if *key_is_str {
                            let ks = strings[vregs[key.0 as usize] as usize].clone();
                            str_maps[id].insert(ks, v);
                        } else {
                            word_maps[id].insert(vregs[key.0 as usize], v);
                        }
                    }
                    IrInst::MapGetOrDefault {
                        dst,
                        map,
                        key,
                        default,
                        key_is_str,
                    } => {
                        let id = vregs[map.0 as usize] as usize;
                        let def = vregs[default.0 as usize];
                        vregs[dst.0 as usize] = if *key_is_str {
                            let ks = &strings[vregs[key.0 as usize] as usize];
                            str_maps[id].get(ks).copied().unwrap_or(def)
                        } else {
                            word_maps[id]
                                .get(&vregs[key.0 as usize])
                                .copied()
                                .unwrap_or(def)
                        };
                    }
                    IrInst::MapHas {
                        dst,
                        map,
                        key,
                        key_is_str,
                    } => {
                        let id = vregs[map.0 as usize] as usize;
                        let has = if *key_is_str {
                            str_maps[id].contains_key(&strings[vregs[key.0 as usize] as usize])
                        } else {
                            word_maps[id].contains_key(&vregs[key.0 as usize])
                        };
                        vregs[dst.0 as usize] = u64::from(has);
                    }
                    IrInst::MapRemove {
                        map,
                        key,
                        key_is_str,
                    } => {
                        let id = vregs[map.0 as usize] as usize;
                        if *key_is_str {
                            let ks = strings[vregs[key.0 as usize] as usize].clone();
                            str_maps[id].remove(&ks);
                        } else {
                            word_maps[id].remove(&vregs[key.0 as usize]);
                        }
                    }
                    IrInst::MapLen { dst, map } => {
                        let id = vregs[map.0 as usize] as usize;
                        let len = word_maps
                            .get(id)
                            .map(|m| m.len())
                            .or_else(|| str_maps.get(id).map(|m| m.len()))
                            .unwrap_or(0);
                        vregs[dst.0 as usize] = len as u64;
                    }
                    IrInst::AllocCap { dst, methods } => {
                        let id = caps.len() as u64;
                        let ms = methods
                            .iter()
                            .map(|(fid, env)| {
                                (*fid, env.iter().map(|r| vregs[r.0 as usize]).collect())
                            })
                            .collect();
                        caps.push(ms);
                        vregs[dst.0 as usize] = id;
                    }
                    IrInst::Call {
                        dst,
                        func: callee,
                        args: cargs,
                    } => {
                        let vals: Vec<u64> = cargs.iter().map(|r| vregs[r.0 as usize]).collect();
                        let res = interp_ir_call(
                            program, *callee, &vals, lists, records, strings, caps, word_maps,
                            str_maps, steps,
                        );
                        if let Some(d) = dst {
                            vregs[d.0 as usize] = res;
                        }
                    }
                    IrInst::CallCap {
                        dst,
                        cap,
                        method_idx,
                        args: cargs,
                    } => {
                        let cid = vregs[cap.0 as usize] as usize;
                        let (fid, env_vals) = caps[cid][*method_idx as usize].clone();
                        let env_rec_id = records.len() as u64;
                        records.push(env_vals);
                        let mut vals = Vec::with_capacity(1 + cargs.len());
                        vals.push(env_rec_id);
                        vals.extend(cargs.iter().map(|r| vregs[r.0 as usize]));
                        let res = interp_ir_call(
                            program, fid, &vals, lists, records, strings, caps, word_maps,
                            str_maps, steps,
                        );
                        if let Some(d) = dst {
                            vregs[d.0 as usize] = res;
                        }
                    }
                    IrInst::CCall { dst, .. } | IrInst::HostStdCall { dst, .. } => {
                        if let Some(d) = dst {
                            vregs[d.0 as usize] = 0;
                        }
                    }
                    IrInst::CCallbackPtr { dst, .. }
                    | IrInst::CMemRead { dst, .. }
                    | IrInst::CReadCStr { dst, .. } => {
                        vregs[dst.0 as usize] = 0;
                    }
                    IrInst::CMemWrite { .. } => {}
                    IrInst::ModLinearSum {
                        dst,
                        init,
                        mul,
                        add,
                        modulus,
                        steps: step_v,
                    } => {
                        let mut s = vregs[init.0 as usize] as i64;
                        let n = vregs[step_v.0 as usize] as i64;
                        let mut acc = 0i64;
                        if n > 0 {
                            assert!(
                                s >= 0 && s < *modulus,
                                "ModLinearSum precondition violated: init={s}, m={modulus}"
                            );
                            for _ in 0..n {
                                s = (s.wrapping_mul(*mul).wrapping_add(*add)) % *modulus;
                                acc = acc.wrapping_add(s);
                            }
                        }
                        vregs[dst.0 as usize] = acc as u64;
                    }
                    IrInst::AssertNonZero { val, reason } => {
                        assert!(vregs[val.0 as usize] != 0, "trap: {reason}");
                    }
                    IrInst::AssertInBounds { list, idx, reason } => {
                        let id = vregs[list.0 as usize] as usize;
                        let i = vregs[idx.0 as usize] as i64;
                        assert!(i >= 0 && (i as usize) < lists[id].len(), "trap: {reason}");
                    }
                    other => panic!("IR interpreter unsupported inst: {other:?}"),
                }
            }
            match blk.term {
                IrTerminator::Jump(bb) => cur = bb,
                IrTerminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    cur = if vregs[cond.0 as usize] != 0 {
                        then_bb
                    } else {
                        else_bb
                    };
                }
                IrTerminator::Return(Some(v)) => return vregs[v.0 as usize],
                IrTerminator::Return(None) => return 0,
                IrTerminator::Trap(ref msg) => panic!("IR interpreter trap: {msg}"),
            }
        }
    }

    #[test]
    fn float_list_sum_requires_positive_zero_seed() {
        let src = r#"
pure function seededFloatSum(xs: List of Decimal) returns Decimal {
    mutable acc = 10000000000000000.0
    for each x in xs {
        set acc to acc + x
    }
    return acc
}

pure function runSeeded() returns Decimal {
    let xs = [1.0, 1.0]
    return seededFloatSum(xs)
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        let seeded_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("seededFloatSum"))
            .unwrap();
        assert!(
            !seeded_fn
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i, IrInst::ListSum { .. })),
            "non-zero float seed must not rewrite into ListSum (breaks IEEE-754 order), got {report:?}"
        );
        // Verify bit-exact result: (1e16 + 1.0) + 1.0 == 1e16, NOT 1e16 + 2.0!
        let src2 = r#"
pure function testSeed() returns Decimal {
    let xs = [1.0, 1.0]
    mutable acc = 10000000000000000.0
    for each x in xs {
        set acc to acc + x
    }
    return acc
}
"#;
        let b2 = lower(src2);
        let (a2, _) = optimized(&b2);
        let expected = interp_ir_fn(&b2, "testSeed", &[]);
        let actual = interp_ir_fn(&a2, "testSeed", &[]);
        assert_eq!(actual, (1e16_f64).to_bits());
        assert_eq!(actual, expected);
    }

    #[test]
    fn deforest_summary_lists_handles_dynamic_append_sum_aliases_and_rejects_unsafe_cases() {
        let src = r#"
pure function dynamicSummary(n: Integer, m: Integer) returns Integer {
    mutable xs: List of Integer = [10, 20]
    mutable s = 1234567
    mutable i = 0
    while i < n {
        set s to (s * 1103515245 + 12345) % 1000003
        append s to xs
        set i to i + 1
    }
    mutable total = 0
    mutable r = 0
    while r < m {
        let v = r % 7
        append v to xs
        set total to total + (sum of xs) + (length of xs)
        set r to r + 1
    }
    return total
}

pure function aliasedAppend() returns Integer {
    mutable a: List of Integer = [3, 4]
    let b = a
    append 5 to a
    return (sum of b) + (length of b)
}

pure function reassignedInLoop(n: Integer) returns Integer {
    mutable acc = 0
    mutable xs: List of Integer = []
    mutable i = 0
    while i < n {
        set xs to [i, i + 1]
        append 7 to xs
        set acc to acc + (sum of xs) + (length of xs)
        set i to i + 1
    }
    return acc
}

pure function indexedListMustNotDeforest(n: Integer) returns Integer {
    mutable xs: List of Integer = []
    mutable i = 0
    while i < n {
        append i to xs
        set i to i + 1
    }
    let first = item at 0 in xs or default 0
    return (sum of xs) + first
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert!(
            report.summary_lists_deforested >= 3,
            "expected dynamicSummary, aliasedAppend, and reassignedInLoop to deforest, got {report:?}"
        );

        for name in ["dynamicSummary", "aliasedAppend", "reassignedInLoop"] {
            let f = after
                .functions
                .iter()
                .find(|f| f.name.ends_with(name))
                .unwrap();
            assert!(
                !f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(
                    i,
                    IrInst::ListNew { .. }
                        | IrInst::ListAppend { .. }
                        | IrInst::ListSum { .. }
                        | IrInst::ListLen { .. }
                )),
                "{name} should have zero remaining list ops:\n{}",
                format_ir(&after)
            );
        }

        // Negative control: indexedListMustNotDeforest must retain ListNew/ListAppend.
        let idx_fn = after
            .functions
            .iter()
            .find(|f| f.name.ends_with("indexedListMustNotDeforest"))
            .unwrap();
        assert!(
            idx_fn
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i, IrInst::ListNew { .. })),
            "indexed list must not be deforested"
        );

        // Differential equivalence against unoptimized IR!
        assert_eq!(
            interp_ir_fn(&after, "dynamicSummary", &[250, 40]),
            interp_ir_fn(&before, "dynamicSummary", &[250, 40])
        );
        assert_eq!(
            interp_ir_fn(&after, "aliasedAppend", &[]),
            interp_ir_fn(&before, "aliasedAppend", &[])
        );
        assert_eq!(interp_ir_fn(&after, "aliasedAppend", &[]) as i64, 15);
        assert_eq!(
            interp_ir_fn(&after, "reassignedInLoop", &[30]),
            interp_ir_fn(&before, "reassignedInLoop", &[30])
        );
        assert_eq!(
            interp_ir_fn(&after, "indexedListMustNotDeforest", &[20]),
            interp_ir_fn(&before, "indexedListMustNotDeforest", &[20])
        );

        // Negative control 2: loaded pointer used after slot reassignment (synthetic IR).
        let mut stale_prog = lower(
            r#"
pure function staleLoad() returns Integer {
    mutable xs: List of Integer = [1, 2]
    set xs to [9]
    return length of xs
}
"#,
        );
        let f = &mut stale_prog.functions[0];
        // Insert: t = load $xs; new = list.new [99]; store $xs, new; len = list.len t; return len
        let slot0 = SlotId(0);
        let v_a = fresh_vreg(f, IrType::Int);
        let v_b = fresh_vreg(f, IrType::Int);
        let v_list1 = fresh_vreg(f, IrType::Ptr);
        let v_t = fresh_vreg(f, IrType::Ptr);
        let v_c = fresh_vreg(f, IrType::Int);
        let v_list2 = fresh_vreg(f, IrType::Ptr);
        let v_len = fresh_vreg(f, IrType::Int);
        f.blocks = vec![IrBlock {
            id: BlockId(0),
            label: "entry".into(),
            insts: vec![
                IrInst::ConstInt { dst: v_a, value: 1 },
                IrInst::ConstInt { dst: v_b, value: 2 },
                IrInst::ListNew {
                    dst: v_list1,
                    elems: vec![v_a, v_b],
                },
                IrInst::StoreSlot {
                    slot: slot0,
                    val: v_list1,
                },
                IrInst::LoadSlot {
                    dst: v_t,
                    slot: slot0,
                },
                IrInst::ConstInt { dst: v_c, value: 99 },
                IrInst::ListNew {
                    dst: v_list2,
                    elems: vec![v_c],
                },
                IrInst::StoreSlot {
                    slot: slot0,
                    val: v_list2,
                },
                IrInst::ListLen {
                    dst: v_len,
                    list: v_t,
                },
            ],
            term: IrTerminator::Return(Some(v_len)),
        }];
        let (stale_opt, stale_rep) = optimized(&stale_prog);
        assert_eq!(stale_rep.summary_lists_deforested, 0);
        assert_eq!(interp_ir_fn(&stale_opt, "staleLoad", &[]) as i64, 2);
    }

    #[test]
    fn accelerate_autonomous_cycles_matches_reference_for_cyclic_and_non_cyclic_loops() {
        let src = r#"
pure function branchyCyclic(n: Integer) returns Integer {
    mutable x = 27
    mutable acc = 0
    mutable i = 0
    while i < n {
        if (x % 2) == 0 {
            set x to (x / 2) + 17
        } else {
            set x to (x * 3) + 5
        }
        if x > 1000000 {
            set x to x - 999983
        }
        set acc to acc + x
        set i to i + 1
    }
    return acc
}

pure function longPeriodNonLinear(n: Integer) returns Integer {
    mutable s = 1234567
    mutable acc = 0
    mutable i = 0
    while i < n {
        set s to (s * s + 7) % 1000003
        set acc to acc + s
        set i to i + 1
    }
    return acc
}

pure function inclusiveBoundMustSkip(n: Integer) returns Integer {
    mutable x = 5
    mutable acc = 0
    mutable i = 0
    while i <= n {
        set x to (x * 3 + 1) % 97
        set acc to acc + x
        set i to i + 1
    }
    return acc
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert_eq!(
            report.cyclic_loops_accelerated, 2,
            "expected branchyCyclic and longPeriodNonLinear to accelerate and inclusiveBoundMustSkip to stay untouched, got {report:?}"
        );

        for n in [0i64, 1, 2, 7, 8, 31, 53, 54, 55, 77, 1000, 12345] {
            let expected = interp_ir_fn(&before, "branchyCyclic", &[n as u64]);
            let actual = interp_ir_fn(&after, "branchyCyclic", &[n as u64]);
            assert_eq!(actual, expected, "branchyCyclic mismatch at n={n}");
        }
        // Non-cyclic / long-period (> 4096) control must continue seamlessly from Brent probe!
        for n in [0i64, 10, 4096, 8191, 8192, 12000] {
            let expected = interp_ir_fn(&before, "longPeriodNonLinear", &[n as u64]);
            let actual = interp_ir_fn(&after, "longPeriodNonLinear", &[n as u64]);
            assert_eq!(actual, expected, "longPeriodNonLinear mismatch at n={n}");
        }
        assert_eq!(
            interp_ir_fn(&after, "inclusiveBoundMustSkip", &[50]),
            interp_ir_fn(&before, "inclusiveBoundMustSkip", &[50])
        );

        // Native x86_64 50M test matching w8 exact output!
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let w8_src = r#"
function main() {
    mutable x = 27
    mutable acc = 0
    mutable i = 0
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
        set i to i + 1
    }
    print("{acc}")
}
"#;
            let w8_before = lower(w8_src);
            let (w8_after, w8_rep) = optimized(&w8_before);
            assert_eq!(w8_rep.cyclic_loops_accelerated, 1);
            let out = run_native(&w8_after);
            assert!(out.status.success(), "{out:?}");
            // Reference 50M value computed in Rust directly:
            let mut x: i64 = 27;
            let mut acc: i64 = 0;
            for _ in 0..50_000_000i64 {
                x = if x % 2 == 0 { (x / 2) + 17 } else { (x * 3) + 5 };
                if x > 1_000_000 {
                    x -= 999_983;
                }
                acc = acc.wrapping_add(x);
            }
            assert_eq!(String::from_utf8_lossy(&out.stdout), format!("{acc}\n"));
        }
    }

    #[test]
    fn accelerate_cyclic_float_accumulators_is_bit_exact_across_ties_binades_and_fallbacks() {
        let src = r#"
pure function w10Kernel(n: Integer) returns Decimal {
    mutable x = 0.5
    mutable acc = 0.0
    mutable i = 0
    while i < n {
        if x < 1.0 {
            set x to (x + 0.75) * 0.75
        } else {
            set x to (x - 0.5) * 0.875
        }
        set acc to acc + x
        set i to i + 1
    }
    return acc
}

pure function negativeMonotonic(n: Integer) returns Decimal {
    mutable x = 0.5
    mutable acc = -1.0
    mutable i = 0
    while i < n {
        if x < 1.0 {
            set x to (x + 0.75) * 0.75
        } else {
            set x to (x - 0.5) * 0.875
        }
        set acc to acc - x
        set i to i + 1
    }
    return acc
}

pure function oddTieStagnation(n: Integer) returns Decimal {
    mutable s = 0
    mutable acc = 4503599627370497.0
    mutable i = 0
    while i < n {
        set s to (s + 1) % 2
        set acc to acc + 0.5
        set i to i + 1
    }
    return acc
}

pure function nearBinadeEdge(n: Integer) returns Decimal {
    mutable s = 0
    mutable acc = 9007199254740982.0
    mutable i = 0
    while i < n {
        set s to (s + 1) % 3
        let term = if s == 0 { 0.500001 } else { 0.500002 }
        set acc to acc + term
        set i to i + 1
    }
    return acc
}

pure function mixedSignFallback(n: Integer) returns Decimal {
    mutable s = 0
    mutable acc = 10.0
    mutable i = 0
    while i < n {
        set s to (s + 1) % 2
        let term = if s == 0 { 1.25 } else { -0.75 }
        set acc to acc + term
        set i to i + 1
    }
    return acc
}

pure function oppositeSignCrossing(n: Integer) returns Decimal {
    mutable s = 0
    mutable acc = -50.0
    mutable i = 0
    while i < n {
        set s to (s + 1) % 2
        let term = if s == 0 { 0.3 } else { 0.7 }
        set acc to acc + term
        set i to i + 1
    }
    return acc
}

pure function allZeroStagnation(n: Integer) returns Decimal {
    mutable s = 0
    mutable acc = -0.0
    mutable i = 0
    while i < n {
        set s to (s + 1) % 2
        set acc to acc + 0.0
        set i to i + 1
    }
    return acc
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert_eq!(
            report.float_cyclic_loops_accelerated, 7,
            "expected all 7 cyclic float loops to emit Pass B, got {report:?}"
        );

        // Compare ALL 64 IEEE-754 BITS against strict unoptimized IR across trip counts!
        for n in [0i64, 1, 5, 138, 143, 256, 260, 265, 270, 500, 4000, 12345] {
            for name in [
                "w10Kernel",
                "negativeMonotonic",
                "oddTieStagnation",
                "nearBinadeEdge",
                "mixedSignFallback",
                "oppositeSignCrossing",
                "allZeroStagnation",
            ] {
                let expected = interp_ir_fn(&before, name, &[n as u64]);
                let actual = interp_ir_fn(&after, name, &[n as u64]);
                assert_eq!(
                    actual, expected,
                    "{name} bit mismatch at n={n}: got 0x{actual:016x} ({}), expected 0x{expected:016x} ({})",
                    f64::from_bits(actual),
                    f64::from_bits(expected)
                );
            }
        }
        // Explicitly assert the odd-mantissa 0.5-ulp tie stagnates at 2^52 + 2!
        assert_eq!(
            interp_ir_fn(&after, "oddTieStagnation", &[5000]),
            0x4330_0000_0000_0002u64
        );

        // Native x86_64 50M w10 test: check ALL 64 BITS (`0x418508fb7dca8ec1`) via bitcast!
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let w10_src = r#"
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
            let w10_before = lower(w10_src);
            let (w10_after, w10_rep) = optimized(&w10_before);
            assert_eq!(w10_rep.float_cyclic_loops_accelerated, 1);
            let out = run_native(&w10_after);
            assert!(out.status.success(), "{out:?}");
            // Exact 50M bit-identical reference value (0x418508fb7dca8ec1 = 44113775.723905094):
            let mut x = 0.5f64;
            let mut acc = 0.0f64;
            for _ in 0..50_000_000 {
                x = if x < 1.0 {
                    (x + 0.75) * 0.75
                } else {
                    (x - 0.5) * 0.875
                };
                acc += x;
            }
            assert_eq!(acc.to_bits(), 0x4185_08fb_7dca_8ec1);
            let printed = String::from_utf8_lossy(&out.stdout).trim().to_string();
            assert!(
                printed.starts_with("44113775.723905"),
                "unexpected w10 native stdout: {printed}"
            );
        }
    }

    #[test]
    fn accelerate_modular_linear_recurrence_and_scalar_float_unroll_are_exact() {
        let src = r#"
pure function lcgPostSum(s0: Integer, n: Integer) returns Integer {
    mutable s = s0
    mutable acc = 0
    mutable i = 0
    while i < n {
        set s to (s * 1103515245 + 12345) % 1000003
        set acc to acc + s
        set i to i + 1
    }
    return acc
}

pure function lcgLiveStateAndPreSub(s0: Integer, n: Integer) returns Integer {
    mutable s = s0
    mutable acc = 100
    mutable i = 0
    while i < n {
        set acc to acc - s
        set s to (s * 1664525 + 1013904223) % 1000003
        set i to i + 1
    }
    return acc + s * 3 + i
}

pure function lcgStateOnly(s0: Integer, n: Integer) returns Integer {
    mutable s = s0
    mutable i = 0
    while i < n {
        set s to (s * 48271 + 17) % 1000000007
        set i to i + 1
    }
    return s
}

pure function lcgOverflowMustSkip(n: Integer) returns Integer {
    mutable s = 7
    mutable acc = 0
    mutable i = 0
    while i < n {
        set s to (s * 10000000000 + 1) % 1000000007
        set acc to acc + s
        set i to i + 1
    }
    return acc
}

pure function deforestedLcgList(n: Integer) returns Integer {
    mutable xs: List of Integer = []
    mutable s = 1234567
    mutable i = 0
    while i < n {
        set s to (s * 1103515245 + 12345) % 1000003
        append s to xs
        set i to i + 1
    }
    return sum of xs
}

pure function chaoticFloatUnroll(n: Integer) returns Decimal {
    mutable x = 0.25
    mutable acc = 0.0
    mutable i = 0
    while i < n {
        set x to (3.99 * x) * (1.0 - x)
        set acc to acc + x
        set i to i + 1
    }
    return acc
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert_eq!(
            report.modular_recurrences_accelerated, 4,
            "expected lcgPostSum, lcgLiveStateAndPreSub, lcgStateOnly, deforestedLcgList to accelerate and lcgOverflowMustSkip to skip, got {report:?}"
        );
        assert!(
            report.loops_unrolled >= 1,
            "expected chaoticFloatUnroll to 4x-unroll, got {report:?}"
        );
        // Verify lcgOverflowMustSkip did NOT get ModLinearSum.
        let ovf_fn = after
            .functions
            .iter()
            .find(|f| f.name == "lcgOverflowMustSkip")
            .unwrap();
        assert!(
            !ovf_fn.blocks.iter().any(|b| b
                .insts
                .iter()
                .any(|i| matches!(i, IrInst::ModLinearSum { .. }))),
            "overflowing LCG must not emit ModLinearSum"
        );

        for s0 in [-10i64, 0, 1, 1234567, 1000002] {
            for n in [-3i64, 0, 1, 2, 3, 15, 16, 17, 31, 32, 33, 257] {
                assert_eq!(
                    interp_ir_fn(&after, "lcgPostSum", &[s0 as u64, n as u64]),
                    interp_ir_fn(&before, "lcgPostSum", &[s0 as u64, n as u64]),
                    "lcgPostSum mismatch for s0={s0}, n={n}"
                );
                assert_eq!(
                    interp_ir_fn(&after, "lcgLiveStateAndPreSub", &[s0 as u64, n as u64]),
                    interp_ir_fn(&before, "lcgLiveStateAndPreSub", &[s0 as u64, n as u64]),
                    "lcgLiveStateAndPreSub mismatch for s0={s0}, n={n}"
                );
                assert_eq!(
                    interp_ir_fn(&after, "lcgStateOnly", &[s0 as u64, n as u64]),
                    interp_ir_fn(&before, "lcgStateOnly", &[s0 as u64, n as u64]),
                    "lcgStateOnly mismatch for s0={s0}, n={n}"
                );
            }
        }
        for n in [0i64, 1, 2, 16, 17, 100] {
            assert_eq!(
                interp_ir_fn(&after, "deforestedLcgList", &[n as u64]),
                interp_ir_fn(&before, "deforestedLcgList", &[n as u64]),
                "deforestedLcgList mismatch for n={n}"
            );
        }
        for n in [0i64, 1, 2, 3, 4, 5, 17, 1000] {
            assert_eq!(
                interp_ir_fn(&after, "chaoticFloatUnroll", &[n as u64]),
                interp_ir_fn(&before, "chaoticFloatUnroll", &[n as u64]),
                "chaoticFloatUnroll bit mismatch for n={n}"
            );
        }
    }

    #[test]
    fn modular_period_reduction_and_pure_prefix_and_const_int_to_str_are_exact() {
        // Test Hull-Dobell (m = 64, P = 64), prime primitive root (m = 97, P = 96),
        // odd-prime even-order pure multiplicative (m = 17, a = 2, b = 0, P = 8),
        // non-repeating large modulus (m = 33554393, N = 10000000 < P/2),
        // and constant-input IntToStr folding.
        let src = r#"
pure function hullDobell(s0: Integer, n: Integer) returns Integer {
    mutable s = s0
    mutable acc = 0
    mutable i = 0
    while i < n {
        set s to (s * 5 + 3) % 64
        set acc to acc + s
        set i to i + 1
    }
    return acc
}

pure function primePrimRoot(s0: Integer, n: Integer) returns Integer {
    mutable s = s0
    mutable acc = 0
    mutable i = 0
    while i < n {
        set s to (s * 5 + 7) % 97
        set acc to acc + s
        set i to i + 1
    }
    return acc
}

pure function primeEvenMult(s0: Integer, n: Integer) returns Integer {
    mutable s = s0
    mutable acc = 0
    mutable i = 0
    while i < n {
        set s to (s * 2 + 0) % 17
        set acc to acc + s
        set i to i + 1
    }
    return acc
}

pure function c1ConstMain() returns Integer {
    mutable s = 1234567
    mutable acc = 0
    mutable i = 0
    while i < 10000000 {
        set s to (s * 1103515245 + 12345) % 1000003
        set acc to acc + s
        set i to i + 1
    }
    return acc
}

pure function c3NonRepeating() returns Integer {
    mutable s = 1234567
    mutable acc = 0
    mutable i = 0
    while i < 10000000 {
        set s to (s * 48271 + 12345) % 33554393
        set acc to acc + s
        set i to i + 1
    }
    return acc
}

function main() {
    print("{c1ConstMain()}")
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);
        assert!(report.modular_recurrences_accelerated >= 5);

        // Verify Hull-Dobell across negative, zero, full periods, and half-period reflections.
        for s0 in [-5i64, 0, 1, 31, 63] {
            for n in [0i64, 1, 2, 31, 32, 33, 62, 63, 64, 65, 95, 96, 97, 250] {
                assert_eq!(
                    interp_ir_fn(&after, "hullDobell", &[s0 as u64, n as u64]),
                    interp_ir_fn(&before, "hullDobell", &[s0 as u64, n as u64]),
                    "hullDobell mismatch s0={s0}, n={n}"
                );
            }
        }
        // Verify prime primitive root including exact fixed point s_fix!
        let p_info = analyze_modular_linear_period(5, 7, 97).unwrap();
        assert_eq!(p_info.period, 96);
        let s_fix = p_info.fixed_point.unwrap();
        assert_eq!((s_fix * 5 + 7) % 97, s_fix);
        for s0 in [-3i64, 0, 1, s_fix, 50, 96] {
            for n in [0i64, 1, 2, 47, 48, 49, 95, 96, 97, 191, 192, 193, 500] {
                assert_eq!(
                    interp_ir_fn(&after, "primePrimRoot", &[s0 as u64, n as u64]),
                    interp_ir_fn(&before, "primePrimRoot", &[s0 as u64, n as u64]),
                    "primePrimRoot mismatch s0={s0}, n={n}"
                );
            }
        }
        // Verify odd-prime even-order pure multiplicative including fixed point 0.
        for s0 in [0i64, 1, 3, 16] {
            for n in [0i64, 1, 4, 5, 7, 8, 9, 15, 16, 17, 100] {
                assert_eq!(
                    interp_ir_fn(&after, "primeEvenMult", &[s0 as u64, n as u64]),
                    interp_ir_fn(&before, "primeEvenMult", &[s0 as u64, n as u64]),
                    "primeEvenMult mismatch s0={s0}, n={n}"
                );
            }
        }
        // c1ConstMain folds completely to a single constant!
        let mut s = 1_234_567i64;
        let mut ref_c1 = 0i64;
        for _ in 0..10_000_000 {
            s = (s * 1_103_515_245 + 12_345) % 1_000_003;
            ref_c1 = ref_c1.wrapping_add(s);
        }
        assert_eq!(interp_ir_fn(&after, "c1ConstMain", &[]) as i64, ref_c1);
        let main_fn = after.functions.iter().find(|f| f.name == "main").unwrap();
        assert!(
            !main_fn
                .blocks
                .iter()
                .any(|b| b.insts.iter().any(|i| matches!(i, IrInst::IntToStr { .. }))),
            "constant main IntToStr should fold to ConstStr"
        );
        assert!(
            after.strings.iter().any(|s| s == &ref_c1.to_string()),
            "expected interned constant string {ref_c1}"
        );
        // c3NonRepeating (N = 10M <= P/2 = 16.77M) must retain bare ModLinearSum!
        let c3_fn = after
            .functions
            .iter()
            .find(|f| f.name == "c3NonRepeating")
            .unwrap();
        assert!(
            c3_fn
                .blocks
                .iter()
                .any(|b| b.insts.iter().any(|i| matches!(i, IrInst::ModLinearSum { .. }))),
            "c3NonRepeating must remain runtime ModLinearSum"
        );
    }

    #[test]
    fn round8_capability_specialization_and_string_compare_fusion_are_exact() {
        let cap_src = r#"
capability Stepper {
    function next(x: Integer) returns Integer
}
function runWithCap(n: Integer) returns Integer uses Stepper {
    mutable x = 1234567
    mutable acc = 0
    mutable i = 0
    while i < n {
        set x to Stepper.next(x)
        set acc to acc + x
        set i to i + 1
    }
    return acc
}
function entry(n: Integer) returns Integer {
    provide {
        Stepper: {
            function next(x: Integer) returns Integer {
                return (x * 48271 + 12345) % 33554393
            }
        }
    } {
        return runWithCap(n)
    }
}
"#;
        let cap_before = lower(cap_src);
        let (cap_after, cap_rep) = optimized(&cap_before);
        assert!(
            cap_rep.capabilities_specialized >= 1,
            "expected capability specialization, got {cap_rep:?}\n{}",
            format_ir(&cap_after)
        );
        let entry_fn = cap_after
            .functions
            .iter()
            .find(|f| f.name.ends_with("entry"))
            .unwrap();
        assert!(
            !entry_fn
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i, IrInst::CallCap { .. })),
            "expected zero CallCap in entry after specialization:\n{}",
            format_ir(&cap_after)
        );
        assert!(
            cap_after.functions.iter().any(|f| {
                f.name.contains("runWithCap")
                    && f.blocks
                        .iter()
                        .flat_map(|b| &b.insts)
                        .any(|i| matches!(i, IrInst::ModLinearSum { .. }))
            }),
            "expected specialized runWithCap to accelerate into ModLinearSum:\n{}",
            format_ir(&cap_after)
        );
        for n in [0i64, 1, 7, 100] {
            assert_eq!(
                interp_ir_fn(&cap_after, "entry", &[n as u64]),
                interp_ir_fn(&cap_before, "entry", &[n as u64]),
                "capability specialization mismatch at n={n}"
            );
        }

        let str_src = r#"
pure function stringChurn(n: Integer) returns Integer {
    mutable hits = 0
    mutable i = 0
    while i < n {
        let a = "item_"
        let b = "{i % 100}"
        let s = "{a}{b}"
        if s == "item_42" {
            set hits to hits + 1
        }
        set i to i + 1
    }
    return hits
}
pure function impossiblePrefix(x: Integer) returns Boolean {
    let s = "foo_{x}"
    return s == "bar_7"
}
"#;
        let str_before = lower(str_src);
        let (str_after, str_rep) = optimized(&str_before);
        assert!(
            str_rep.string_compares_fused >= 2,
            "expected string compares fused, got {str_rep:?}\n{}",
            format_ir(&str_after)
        );
        let churn_fn = str_after
            .functions
            .iter()
            .find(|f| f.name.ends_with("stringChurn"))
            .unwrap();
        assert!(
            !churn_fn
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i, IrInst::StrConcat { .. } | IrInst::IntToStr { .. })),
            "expected zero StrConcat/IntToStr in stringChurn:\n{}",
            format_ir(&str_after)
        );
        for n in [0i64, 42, 43, 250] {
            assert_eq!(
                interp_ir_fn(&str_after, "stringChurn", &[n as u64]),
                interp_ir_fn(&str_before, "stringChurn", &[n as u64]),
                "stringChurn mismatch at n={n}"
            );
        }
        assert_eq!(interp_ir_fn(&str_after, "impossiblePrefix", &[7]), 0);
    }

    #[test]
    fn round8_bounds_elimination_soa_and_vector_kernels_are_exact() {
        let src = r#"
record Point {
    x: Integer,
    y: Integer,
    z: Integer
}

pure function sieveCount(n: Integer) returns Integer {
    mutable isPrime: List of Integer = []
    mutable i = 0
    while i < n {
        append 1 to isPrime
        set i to i + 1
    }
    mutable p = 2
    while p * p < n {
        if (item at p in isPrime or default 0) == 1 {
            mutable m = p * p
            while m < n {
                isPrime[m] = 0
                set m to m + p
            }
        }
        set p to p + 1
    }
    mutable cnt = 0
    mutable k = 2
    while k < n {
        set cnt to cnt + (item at k in isPrime or default 0)
        set k to k + 1
    }
    return cnt
}

pure function soaWeightedScan(n: Integer) returns Integer {
    mutable pts: List of Point = []
    mutable s = 987654
    mutable i = 0
    while i < n {
        set s to (s * 48271 + 12345) % 33554393
        append Point { x: s, y: s + 3, z: s % 997 } to pts
        set i to i + 1
    }
    let zero = Point { x: 0, y: 0, z: 0 }
    mutable j = 0
    mutable acc = 0
    while j < n {
        let p = item at j in pts or default zero
        set acc to acc + p.x + p.y * 2 + p.z * 3
        set j to j + 1
    }
    return acc
}

pure function intAndFloatDot(n: Integer) returns Decimal {
    mutable xs: List of Integer = []
    mutable ys: List of Integer = []
    mutable fx: List of Decimal = []
    mutable fy: List of Decimal = []
    mutable a0: Decimal = 0.13
    mutable b0: Decimal = 0.29
    mutable i = 0
    while i < n {
        let vx = i * 3 + 1
        let vy = i * 5 + 2
        append vx to xs
        append vy to ys
        append a0 to fx
        append b0 to fy
        set a0 to a0 + 0.01
        set b0 to b0 + 0.03
        set i to i + 1
    }
    mutable idot = 0
    mutable j = 0
    while j < n {
        let a = item at j in xs or default 0
        let b = item at j in ys or default 0
        set idot to idot + a * b
        set j to j + 1
    }
    mutable fdot: Decimal = 0.0
    mutable k = 0
    while k < n {
        let a = item at k in fx or default 0.0
        let b = item at k in fy or default 0.0
        set fdot to fdot + a * b
        set k to k + 1
    }
    if idot > 0 {
        return fdot
    }
    return fdot + 1.0
}

pure function matmulSmall(n: Integer) returns Decimal {
    mutable a: List of Decimal = []
    mutable b: List of Decimal = []
    mutable av0: Decimal = 0.01
    mutable bv0: Decimal = 0.02
    mutable i = 0
    while i < n * n {
        append av0 to a
        append bv0 to b
        set av0 to av0 + 0.01
        set bv0 to bv0 + 0.03
        set i to i + 1
    }
    mutable total: Decimal = 0.0
    mutable row = 0
    while row < n {
        mutable col = 0
        while col < n {
            mutable k = 0
            mutable sum: Decimal = 0.0
            while k < n {
                let av = item at (row * n + k) in a or default 0.0
                let bv = item at (k * n + col) in b or default 0.0
                set sum to sum + av * bv
                set k to k + 1
            }
            set total to total + sum
            set col to col + 1
        }
        set row to row + 1
    }
    return total
}

pure function nestedFloatChains(steps: Integer) returns Decimal {
    mutable total: Decimal = 0.0
    mutable seed: Decimal = 0.21
    mutable c = 0
    while c < 8 {
        mutable x: Decimal = seed
        mutable acc: Decimal = 0.0
        mutable i = 0
        while i < steps {
            set x to 3.99 * x * (1.0 - x)
            set acc to acc + x
            set i to i + 1
        }
        set total to total + acc
        set seed to seed + 0.03
        set c to c + 1
    }
    return total
}

pure function slpFloatChains(steps: Integer) returns Decimal {
    mutable x0: Decimal = 0.21
    mutable a0: Decimal = 0.0
    mutable x1: Decimal = 0.24
    mutable a1: Decimal = 0.0
    mutable x2: Decimal = 0.27
    mutable a2: Decimal = 0.0
    mutable x3: Decimal = 0.30
    mutable a3: Decimal = 0.0
    mutable i = 0
    while i < steps {
        set x0 to 3.99 * x0 * (1.0 - x0)
        set a0 to a0 + x0
        set x1 to 3.99 * x1 * (1.0 - x1)
        set a1 to a1 + x1
        set x2 to 3.99 * x2 * (1.0 - x2)
        set a2 to a2 + x2
        set x3 to 3.99 * x3 * (1.0 - x3)
        set a3 to a3 + x3
        set i to i + 1
    }
    return a0 + a1 + a2 + a3
}

pure function coupledMod(steps: Integer) returns Integer {
    mutable a = 11
    mutable b = 23
    mutable c = 37
    mutable acc = 0
    mutable i = 0
    while i < steps {
        set a to (a * 3 + b + 1) % 10000019
        set b to (b * 5 + c + 2) % 10000019
        set c to (c * 7 + a + 3) % 10000019
        set acc to acc + a + b * 2 + c * 3
        set i to i + 1
    }
    return acc
}

pure function nonZeroSeedFloatDotMustNotVectorize(n: Integer) returns Decimal {
    mutable fx: List of Decimal = []
    mutable fy: List of Decimal = []
    mutable i = 0
    while i < n {
        append 1.0 to fx
        append 1.0 to fy
        set i to i + 1
    }
    mutable fdot: Decimal = 10000000000000000.0
    mutable j = 0
    while j < n {
        let a = item at j in fx or default 0.0
        let b = item at j in fy or default 0.0
        set fdot to fdot + a * b
        set j to j + 1
    }
    return fdot
}
"#;
        let before = lower(src);
        let (after, report) = optimized(&before);

        assert!(
            report.bounds_checks_elided >= 4,
            "expected bounds checks elided, got {report:?}"
        );
        assert!(
            report.soa_lists_split >= 1,
            "expected SoA list split, got {report:?}"
        );
        assert!(
            report.vector_kernels_recognized >= 6,
            "expected >= 6 vector kernels (wsum, idot, fdot, matmul, nested batch, slp batch, coupled mod), got {report:?}\n{}",
            format_ir(&after)
        );

        let has_inst = |name: &str, pred: fn(&IrInst) -> bool| -> bool {
            after
                .functions
                .iter()
                .find(|f| f.name.ends_with(name))
                .unwrap()
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(pred)
        };

        // Sieve: AssertInBounds eliminated, ListGet emitted!
        assert!(
            !has_inst("sieveCount", |i| matches!(i, IrInst::AssertInBounds { .. })),
            "expected AssertInBounds eliminated in sieveCount:\n{}",
            format_ir(&after)
        );
        assert!(has_inst("sieveCount", |i| matches!(i, IrInst::ListGet { .. })));

        // SoA + ListWeightedSum: zero AllocRecord left in soaWeightedScan!
        assert!(
            !has_inst("soaWeightedScan", |i| matches!(i, IrInst::AllocRecord { .. })),
            "expected zero AllocRecord after SoA split:\n{}",
            format_ir(&after)
        );
        assert!(has_inst("soaWeightedScan", |i| matches!(i, IrInst::ListWeightedSum { .. })));

        // ListDot int + float, MatMulSum, SimdFloatBatch (Forms 1 & 2), CoupledModSum:
        assert!(has_inst("intAndFloatDot", |i| matches!(i, IrInst::ListDot { is_float: false, .. })));
        assert!(has_inst("intAndFloatDot", |i| matches!(i, IrInst::ListDot { is_float: true, associative: false, .. })));
        assert!(has_inst("matmulSmall", |i| matches!(i, IrInst::MatMulSum { .. })));
        assert!(has_inst("nestedFloatChains", |i| matches!(i, IrInst::SimdFloatBatch { .. })));
        assert!(
            has_inst("slpFloatChains", |i| matches!(i, IrInst::SimdFloatBatch { .. })),
            "expected SimdFloatBatch in slpFloatChains:\n{}",
            format_ir(&after)
        );
        assert!(has_inst("coupledMod", |i| matches!(i, IrInst::CoupledModSum { .. })));

        // Soundness guard: non-zero seeded float dot must NOT rewrite to ListDot!
        assert!(
            !has_inst("nonZeroSeedFloatDotMustNotVectorize", |i| matches!(i, IrInst::ListDot { .. })),
            "non-zero float dot seed must NOT emit ListDot"
        );

        // Bit-for-bit differential verification against unoptimized IR!
        for n in [0i64, 2, 10, 30, 100] {
            assert_eq!(
                interp_ir_fn(&after, "sieveCount", &[n as u64]),
                interp_ir_fn(&before, "sieveCount", &[n as u64]),
                "sieveCount mismatch at n={n}"
            );
        }
        for n in [0i64, 1, 7, 50] {
            assert_eq!(
                interp_ir_fn(&after, "soaWeightedScan", &[n as u64]),
                interp_ir_fn(&before, "soaWeightedScan", &[n as u64]),
                "soaWeightedScan mismatch at n={n}"
            );
            assert_eq!(
                interp_ir_fn(&after, "intAndFloatDot", &[n as u64]),
                interp_ir_fn(&before, "intAndFloatDot", &[n as u64]),
                "intAndFloatDot mismatch at n={n}"
            );
        }
        for n in [0i64, 1, 4, 9] {
            assert_eq!(
                interp_ir_fn(&after, "matmulSmall", &[n as u64]),
                interp_ir_fn(&before, "matmulSmall", &[n as u64]),
                "matmulSmall mismatch at n={n}"
            );
        }
        for steps in [0i64, 1, 5, 40] {
            assert_eq!(
                interp_ir_fn(&after, "nestedFloatChains", &[steps as u64]),
                interp_ir_fn(&before, "nestedFloatChains", &[steps as u64]),
                "nestedFloatChains bit-exact mismatch at steps={steps}"
            );
            assert_eq!(
                interp_ir_fn(&after, "slpFloatChains", &[steps as u64]),
                interp_ir_fn(&before, "slpFloatChains", &[steps as u64]),
                "slpFloatChains bit-exact mismatch at steps={steps}"
            );
            assert_eq!(
                interp_ir_fn(&after, "coupledMod", &[steps as u64]),
                interp_ir_fn(&before, "coupledMod", &[steps as u64]),
                "coupledMod mismatch at steps={steps}"
            );
        }
        assert_eq!(
            interp_ir_fn(&after, "nonZeroSeedFloatDotMustNotVectorize", &[2]),
            (1e16_f64).to_bits()
        );
    }
}
