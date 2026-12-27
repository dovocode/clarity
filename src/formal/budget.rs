//! Static proof-backed resource budgets and static profile/trap auditing.
//!
//! Unlike Blood's `@budget(max_heap_allocs: 0)`, which emits runtime TLS deadline counters
//! (`@__blood_heap_deadline`) and disables inlining, Clarity verifies `max allocs`, `max steps`,
//! and `max stack` **statically** on the optimized SSA IR (after SROA, inlining, and `dvc4`
//! check elimination) with ZERO runtime overhead and ZERO inlining penalties.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;

use crate::ir::opt::OptimizationReport;
use crate::ir::{
    BlockId, FuncId, IrBinOp, IrFunction, IrInst, IrProgram, IrTerminator, IrType, SlotId, VReg,
};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BudgetSpec {
    pub max_allocs: Option<u64>,
    pub max_steps: Option<u64>,
    pub max_stack_depth: Option<u64>,
}

impl BudgetSpec {
    pub fn is_empty(&self) -> bool {
        self.max_allocs.is_none() && self.max_steps.is_none() && self.max_stack_depth.is_none()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionStaticMetrics {
    pub name: String,
    pub is_pure: bool,
    pub instruction_count: usize,
    pub direct_allocs: u64,
    pub transitive_allocs: Option<u64>,
    pub is_zero_alloc: bool,
    pub is_arena_reclaimable: bool,
    pub worst_case_steps: Option<u64>,
    pub max_call_depth: Option<u64>,
    pub is_tail_recursive_constant_stack: bool,
    pub remaining_div_checks: usize,
    pub remaining_bounds_checks: usize,
    pub remaining_traps: usize,
    pub has_unbounded_loop: bool,
    pub allocating_callees: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BudgetVerdict {
    Proved {
        actual_bound: u64,
        limit: u64,
    },
    Exceeded {
        actual_bound: Option<u64>,
        limit: u64,
        reason: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BudgetCheckOutcome {
    pub function_name: String,
    pub resource: String,
    pub limit: u64,
    pub verdict: BudgetVerdict,
}

#[derive(Debug, Clone)]
pub struct StaticProfileReport {
    pub project_name: String,
    pub functions: Vec<FunctionStaticMetrics>,
    pub total_eliminated_checks: usize,
    pub total_branches_pruned: usize,
    pub total_functions_inlined: usize,
    pub total_remaining_traps: usize,
    pub zero_alloc_functions: usize,
    pub budget_outcomes: Vec<BudgetCheckOutcome>,
}

impl StaticProfileReport {
    pub fn has_budget_failures(&self) -> bool {
        self.budget_outcomes
            .iter()
            .any(|b| matches!(b.verdict, BudgetVerdict::Exceeded { .. }))
    }

    pub fn budgets_proved_count(&self) -> usize {
        self.budget_outcomes
            .iter()
            .filter(|b| matches!(b.verdict, BudgetVerdict::Proved { .. }))
            .count()
    }
}

fn is_alloc_inst(inst: &IrInst) -> bool {
    matches!(
        inst,
        IrInst::AllocRecord { .. }
            | IrInst::ListNew { .. }
            | IrInst::ListTake { .. }
            | IrInst::StrConcat { .. }
            | IrInst::IntToStr { .. }
            | IrInst::FloatToStr { .. }
            | IrInst::BoolToStr { .. }
            | IrInst::AllocCap { .. }
            | IrInst::FileRead { .. }
            | IrInst::ListAppend { .. }
            | IrInst::MapNew { .. }
            | IrInst::MapSet { .. }
    )
}

fn is_arena_reclaimable_fn(f: &IrFunction) -> bool {
    let scalar = |ty: IrType| matches!(ty, IrType::Int | IrType::Float | IrType::Bool | IrType::Void);
    if !scalar(f.return_type) {
        return false;
    }
    let mut allocates = false;
    for blk in &f.blocks {
        for inst in &blk.insts {
            if is_alloc_inst(inst) {
                allocates = true;
            }
            match inst {
                IrInst::CallCap { .. }
                | IrInst::CCall { .. }
                | IrInst::CCallbackPtr { .. }
                | IrInst::CMemRead { .. }
                | IrInst::CMemWrite { .. }
                | IrInst::CReadCStr { .. }
                | IrInst::HostStdCall { .. } => return false,
                IrInst::Call { args, .. }
                    if args
                        .iter()
                        .any(|a| !scalar(f.vreg_types.get(a.0 as usize).copied().unwrap_or(IrType::Ptr))) =>
                {
                    return false;
                }
                _ => {}
            }
        }
    }
    allocates
}

fn is_self_tail_recursive(f: &IrFunction) -> bool {
    let mut has_self_call = false;
    for blk in &f.blocks {
        for (idx, inst) in blk.insts.iter().enumerate() {
            if let IrInst::Call { dst, func, .. } = *inst
                && func == f.id
            {
                has_self_call = true;
                let is_last = idx + 1 == blk.insts.len()
                    || blk.insts[idx + 1..].iter().all(|i| matches!(i, IrInst::Nop));
                let returns_call = match (dst, &blk.term) {
                    (Some(d), IrTerminator::Return(Some(r))) => d == *r,
                    (None, IrTerminator::Return(None)) => true,
                    _ => false,
                };
                if !(is_last && returns_call) {
                    return false;
                }
            }
        }
    }
    has_self_call
}

fn block_succs(term: &IrTerminator) -> Vec<BlockId> {
    match *term {
        IrTerminator::Jump(b) => vec![b],
        IrTerminator::Branch {
            then_bb, else_bb, ..
        } => vec![then_bb, else_bb],
        IrTerminator::Return(_) | IrTerminator::Trap(_) => Vec::new(),
    }
}

/// Attempts to derive an exact static trip-count upper bound for a simple counted loop
/// whose header compares a single induction slot against a constant bound with constant step.
fn extract_simple_loop_trip_bound(
    f: &IrFunction,
    header_idx: usize,
    body_blocks: &HashSet<usize>,
) -> Option<u64> {
    // Collect constant integers defined outside the loop and slot initializers before the loop.
    let mut consts: HashMap<VReg, i64> = HashMap::new();
    let mut init_slots: HashMap<SlotId, i64> = HashMap::new();
    for (bi, blk) in f.blocks.iter().enumerate() {
        for inst in &blk.insts {
            if let IrInst::ConstInt { dst, value } = *inst {
                consts.insert(dst, value);
            }
            if !body_blocks.contains(&bi)
                && let IrInst::StoreSlot { slot, val } = *inst
                && let Some(&c) = consts.get(&val)
            {
                init_slots.insert(slot, c);
            }
        }
    }

    // Inspect the header (top-tested loop) or unique latch block (rotated bottom-tested loop)
    // for a `slot <op> bound` comparison, tracking both `LoadSlot` and `StoreSlot` values.
    let header_id = f.blocks[header_idx].id;
    let mut cmp_blocks = vec![header_idx];
    for &bi in body_blocks {
        if bi != header_idx
            && let IrTerminator::Branch {
                then_bb, else_bb, ..
            } = f.blocks[bi].term
            && (then_bb == header_id || else_bb == header_id)
        {
            cmp_blocks.push(bi);
        }
    }

    let mut cmp: Option<(IrBinOp, SlotId, i64)> = None;
    for blk_idx in cmp_blocks {
        let blk = &f.blocks[blk_idx];
        let IrTerminator::Branch { cond, .. } = blk.term else {
            continue;
        };
        let mut slot_vals: HashMap<VReg, SlotId> = HashMap::new();
        for inst in &blk.insts {
            match *inst {
                IrInst::LoadSlot { dst, slot } => {
                    slot_vals.insert(dst, slot);
                }
                IrInst::StoreSlot { slot, val } => {
                    slot_vals.insert(val, slot);
                }
                IrInst::BinOp { dst, op, lhs, rhs } if dst == cond => {
                    if let (Some(&s), Some(&b)) = (slot_vals.get(&lhs), consts.get(&rhs)) {
                        cmp = Some((op, s, b));
                    }
                }
                _ => {}
            }
        }
        if cmp.is_some() {
            break;
        }
    }
    let (cmp_op, ind_slot, bound) = cmp?;
    let init_val = *init_slots.get(&ind_slot)?;

    // Look for a single monotonic `ind_slot = ind_slot +/- const_step` update in the loop body.
    let mut step: Option<i64> = None;
    for &bi in body_blocks {
        let blk = &f.blocks[bi];
        let mut local_loads: HashMap<VReg, SlotId> = HashMap::new();
        let mut step_exprs: HashMap<VReg, i64> = HashMap::new();
        for inst in &blk.insts {
            match *inst {
                IrInst::LoadSlot { dst, slot } => {
                    local_loads.insert(dst, slot);
                }
                IrInst::BinOp { dst, op, lhs, rhs } => {
                    if let (Some(&s), Some(&c)) = (local_loads.get(&lhs), consts.get(&rhs))
                        && s == ind_slot
                    {
                        match op {
                            IrBinOp::Add => {
                                step_exprs.insert(dst, c);
                            }
                            IrBinOp::Sub => {
                                step_exprs.insert(dst, -c);
                            }
                            _ => {}
                        }
                    }
                }
                IrInst::StoreSlot { slot, val } if slot == ind_slot => {
                    let delta = *step_exprs.get(&val)?;
                    if step.is_some() {
                        return None;
                    }
                    step = Some(delta);
                }
                _ => {}
            }
        }
    }

    let delta = step?;
    match cmp_op {
        IrBinOp::Lt if delta > 0 => {
            if init_val >= bound {
                Some(0)
            } else {
                let diff = (bound as i128 - init_val as i128) as u128;
                let trips = diff.div_ceil(delta as u128);
                u64::try_from(trips).ok()
            }
        }
        IrBinOp::Lte if delta > 0 => {
            if init_val > bound {
                Some(0)
            } else {
                let diff = (bound as i128 - init_val as i128 + 1) as u128;
                let trips = diff.div_ceil(delta as u128);
                u64::try_from(trips).ok()
            }
        }
        IrBinOp::Gt if delta < 0 => {
            if init_val <= bound {
                Some(0)
            } else {
                let diff = (init_val as i128 - bound as i128) as u128;
                let trips = diff.div_ceil((-delta) as u128);
                u64::try_from(trips).ok()
            }
        }
        IrBinOp::Gte if delta < 0 => {
            if init_val < bound {
                Some(0)
            } else {
                let diff = (init_val as i128 - bound as i128 + 1) as u128;
                let trips = diff.div_ceil((-delta) as u128);
                u64::try_from(trips).ok()
            }
        }
        _ => None,
    }
}

struct FunctionLocalSummary {
    inst_count: usize,
    direct_allocs: u64,
    local_steps: Option<u64>,
    has_unbounded_loop: bool,
    loop_multiplier: Option<u64>,
    remaining_div: usize,
    remaining_bounds: usize,
    remaining_traps: usize,
    callees: Vec<FuncId>,
    has_indirect_cap_call: bool,
    self_tail_recursive: bool,
    has_self_call: bool,
}

fn summarize_function_local(f: &IrFunction) -> FunctionLocalSummary {
    let n = f.blocks.len();
    let idx_map: HashMap<BlockId, usize> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();

    let mut preds = vec![Vec::new(); n];
    for (i, b) in f.blocks.iter().enumerate() {
        for s in block_succs(&b.term) {
            if let Some(&si) = idx_map.get(&s) {
                preds[si].push(i);
            }
        }
    }

    // Detect backedges via simple DFS / dominance check (block index <= dominates in structured IR,
    // verified with standard iterative dominators).
    let mut dom = vec![vec![true; n]; n];
    if let Some(&entry) = idx_map.get(&BlockId(0)) {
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
                    for k in 0..n {
                        next[k] &= dom[p][k];
                    }
                }
                next[b] = true;
                if next != dom[b] {
                    dom[b] = next;
                    changed = true;
                }
            }
        }
    }

    let mut loop_headers: HashMap<usize, HashSet<usize>> = HashMap::new();
    for (tail, blk) in f.blocks.iter().enumerate() {
        for s in block_succs(&blk.term) {
            if let Some(&hdr) = idx_map.get(&s)
                && dom[tail][hdr]
            {
                let entry = loop_headers.entry(hdr).or_default();
                entry.insert(hdr);
                let mut stack = vec![tail];
                while let Some(u) = stack.pop() {
                    if entry.insert(u) {
                        for &p in &preds[u] {
                            if !entry.contains(&p) {
                                stack.push(p);
                            }
                        }
                    }
                }
            }
        }
    }

    let mut block_trip_mult = vec![Some(1u64); n];
    let mut has_unbounded_loop = false;
    let mut max_loop_mult: Option<u64> = Some(1);
    for (hdr, body) in &loop_headers {
        let bound = extract_simple_loop_trip_bound(f, *hdr, body);
        match bound {
            Some(trips) => {
                let header_execs = trips.saturating_add(1);
                for &bi in body {
                    let mult = if bi == *hdr { header_execs } else { trips };
                    block_trip_mult[bi] = block_trip_mult[bi]
                        .and_then(|prev| prev.checked_mul(mult.max(1)));
                }
                max_loop_mult = max_loop_mult.map(|m| m.max(header_execs));
            }
            None => {
                has_unbounded_loop = true;
                max_loop_mult = None;
                for &bi in body {
                    block_trip_mult[bi] = None;
                }
            }
        }
    }

    let mut inst_count = 0usize;
    let mut direct_allocs = 0u64;
    let mut remaining_div = 0usize;
    let mut remaining_bounds = 0usize;
    let mut remaining_traps = 0usize;
    let mut callees = Vec::new();
    let mut has_indirect_cap_call = false;
    let mut has_self_call = false;

    let mut const_ints: HashMap<VReg, i64> = HashMap::new();
    for blk in &f.blocks {
        for inst in &blk.insts {
            if let IrInst::ConstInt { dst, value } = *inst {
                const_ints.insert(dst, value);
            }
        }
    }

    let mut total_steps: Option<u64> = Some(0);
    for (bi, blk) in f.blocks.iter().enumerate() {
        let mut blk_steps = 1u64; // terminator counts as 1 step
        for inst in &blk.insts {
            if matches!(inst, IrInst::Nop) {
                continue;
            }
            inst_count += 1;
            blk_steps = blk_steps.saturating_add(1);
            if is_alloc_inst(inst) {
                direct_allocs = direct_allocs.saturating_add(1);
            }
            match *inst {
                IrInst::AssertNonZero { .. } => remaining_div += 1,
                IrInst::AssertInBounds { .. } => remaining_bounds += 1,
                IrInst::ModLinearSum { steps, .. }
                | IrInst::CoupledModSum { steps, .. } => {
                    if let Some(&k) = const_ints.get(&steps) {
                        if k > 0 {
                            blk_steps = blk_steps.saturating_add(k as u64);
                        }
                    } else {
                        has_unbounded_loop = true;
                        max_loop_mult = None;
                        total_steps = None;
                    }
                }
                IrInst::ListDot { len, .. } | IrInst::ListWeightedSum { len, .. } => {
                    if let Some(&k) = const_ints.get(&len) {
                        if k > 0 {
                            blk_steps = blk_steps.saturating_add(k as u64);
                        }
                    } else {
                        has_unbounded_loop = true;
                        max_loop_mult = None;
                        total_steps = None;
                    }
                }
                IrInst::MatMulSum {
                    rows, inner, cols, ..
                } => {
                    if let (Some(&r), Some(&k), Some(&c)) = (
                        const_ints.get(&rows),
                        const_ints.get(&inner),
                        const_ints.get(&cols),
                    ) {
                        if r > 0 && k > 0 && c > 0 {
                            let ops = (r as u64)
                                .saturating_mul(k as u64)
                                .saturating_mul(c as u64);
                            blk_steps = blk_steps.saturating_add(ops);
                        }
                    } else {
                        has_unbounded_loop = true;
                        max_loop_mult = None;
                        total_steps = None;
                    }
                }
                IrInst::SimdFloatBatch { chains, steps, .. } => {
                    if let (Some(&c), Some(&s)) =
                        (const_ints.get(&chains), const_ints.get(&steps))
                    {
                        if c > 0 && s > 0 {
                            blk_steps =
                                blk_steps.saturating_add((c as u64).saturating_mul(s as u64));
                        }
                    } else {
                        has_unbounded_loop = true;
                        max_loop_mult = None;
                        total_steps = None;
                    }
                }
                IrInst::Call { func, .. } => {
                    if func == f.id {
                        has_self_call = true;
                    } else if !callees.contains(&func) {
                        callees.push(func);
                    }
                }
                IrInst::CallCap { .. }
                | IrInst::CCall { .. }
                | IrInst::CCallbackPtr { .. }
                | IrInst::CMemRead { .. }
                | IrInst::CMemWrite { .. }
                | IrInst::CReadCStr { .. }
                | IrInst::HostStdCall { .. } => {
                    has_indirect_cap_call = true;
                }
                _ => {}
            }
        }
        if matches!(blk.term, IrTerminator::Trap(_)) {
            remaining_traps += 1;
        }
        total_steps = match (total_steps, block_trip_mult[bi]) {
            (Some(acc), Some(mult)) => acc.checked_add(blk_steps.saturating_mul(mult)),
            _ => None,
        };
    }

    let self_tail_recursive = is_self_tail_recursive(f);
    if has_self_call {
        // Recursive step count is unbounded unless proven via a separate termination measure.
        total_steps = None;
    }

    FunctionLocalSummary {
        inst_count,
        direct_allocs,
        local_steps: total_steps,
        has_unbounded_loop,
        loop_multiplier: max_loop_mult,
        remaining_div,
        remaining_bounds,
        remaining_traps,
        callees,
        has_indirect_cap_call,
        self_tail_recursive,
        has_self_call,
    }
}

/// Analyzes an optimized `IrProgram`, computing per-function static metrics and verifying every
/// declared `BudgetSpec` statically with zero runtime overhead.
pub fn analyze_ir_profile(
    ir: &IrProgram,
    opt_report: &OptimizationReport,
    budgets: &BTreeMap<String, BudgetSpec>,
) -> StaticProfileReport {
    let locals: Vec<FunctionLocalSummary> = ir
        .functions
        .iter()
        .map(summarize_function_local)
        .collect();

    // Compute transitive allocations, worst-case steps, and call depth with cycle detection.
    fn compute_transitive(
        fid: usize,
        ir: &IrProgram,
        locals: &[FunctionLocalSummary],
        visiting: &mut HashSet<usize>,
        memo: &mut HashMap<usize, (Option<u64>, Option<u64>, Option<u64>, Vec<String>)>,
    ) -> (Option<u64>, Option<u64>, Option<u64>, Vec<String>) {
        if let Some(res) = memo.get(&fid) {
            return res.clone();
        }
        if !visiting.insert(fid) {
            return (None, None, None, Vec::new());
        }

        let loc = &locals[fid];
        let mut allocs: Option<u64> = if loc.direct_allocs > 0 && loc.has_unbounded_loop {
            None
        } else {
            loc.loop_multiplier
                .map(|m| loc.direct_allocs.saturating_mul(m))
                .or_else(|| (loc.direct_allocs == 0).then_some(0))
        };
        let mut steps = loc.local_steps;
        let mut depth: Option<u64> = if loc.has_self_call && !loc.self_tail_recursive {
            None
        } else {
            Some(1)
        };
        let mut alloc_callees = Vec::new();
        if loc.direct_allocs > 0 {
            alloc_callees.push(ir.functions[fid].name.clone());
        }
        if loc.has_indirect_cap_call {
            allocs = None;
            steps = None;
            depth = None;
            alloc_callees.push("<capability-call>".to_string());
        }

        for &callee_id in &loc.callees {
            let cid = callee_id.0 as usize;
            let (c_alloc, c_steps, c_depth, c_names) =
                compute_transitive(cid, ir, locals, visiting, memo);
            for cname in c_names {
                if !alloc_callees.contains(&cname) {
                    alloc_callees.push(cname);
                }
            }
            allocs = match (allocs, c_alloc, loc.loop_multiplier) {
                (Some(a), Some(0), _) => Some(a),
                (Some(a), Some(ca), Some(mult)) => a.checked_add(ca.saturating_mul(mult)),
                _ => None,
            };
            steps = match (steps, c_steps, loc.loop_multiplier) {
                (Some(s), Some(cs), Some(mult)) => s.checked_add(cs.saturating_mul(mult)),
                _ => None,
            };
            depth = match (depth, c_depth) {
                (Some(d), Some(cd)) => Some(d.max(cd.saturating_add(1))),
                _ => None,
            };
        }

        if loc.has_self_call && allocs != Some(0) {
            allocs = None;
        }

        visiting.remove(&fid);
        let result = (allocs, steps, depth, alloc_callees);
        memo.insert(fid, result.clone());
        result
    }

    let mut memo = HashMap::new();
    let mut functions = Vec::with_capacity(ir.functions.len());
    let mut total_remaining_traps = 0usize;
    let mut zero_alloc_functions = 0usize;

    for (idx, f) in ir.functions.iter().enumerate() {
        let mut visiting = HashSet::new();
        let (t_allocs, w_steps, max_depth, alloc_callees) =
            compute_transitive(idx, ir, &locals, &mut visiting, &mut memo);
        let loc = &locals[idx];
        let is_zero_alloc = t_allocs == Some(0);
        if is_zero_alloc {
            zero_alloc_functions += 1;
        }
        let fn_traps = loc.remaining_div + loc.remaining_bounds + loc.remaining_traps;
        total_remaining_traps += fn_traps;
        functions.push(FunctionStaticMetrics {
            name: f.name.clone(),
            is_pure: f.hints.is_pure,
            instruction_count: loc.inst_count,
            direct_allocs: loc.direct_allocs,
            transitive_allocs: t_allocs,
            is_zero_alloc,
            is_arena_reclaimable: is_arena_reclaimable_fn(f),
            worst_case_steps: w_steps,
            max_call_depth: max_depth,
            is_tail_recursive_constant_stack: loc.self_tail_recursive,
            remaining_div_checks: loc.remaining_div,
            remaining_bounds_checks: loc.remaining_bounds,
            remaining_traps: loc.remaining_traps,
            has_unbounded_loop: loc.has_unbounded_loop,
            allocating_callees: alloc_callees,
        });
    }

    let mut budget_outcomes = Vec::new();
    for (fn_name, spec) in budgets {
        let metrics = functions
            .iter()
            .find(|m| m.name == *fn_name || m.name.ends_with(&format!("__{fn_name}")));
        let Some(m) = metrics else {
            continue;
        };
        if let Some(limit) = spec.max_allocs {
            let verdict = match m.transitive_allocs {
                Some(actual) if actual <= limit => BudgetVerdict::Proved {
                    actual_bound: actual,
                    limit,
                },
                actual => {
                    let who = if m.allocating_callees.is_empty() {
                        "unbounded allocation path".to_string()
                    } else {
                        format!("allocating path: {}", m.allocating_callees.join(" -> "))
                    };
                    BudgetVerdict::Exceeded {
                        actual_bound: actual,
                        limit,
                        reason: format!(
                            "static allocation bound {:?} exceeds max allocs {} ({})",
                            actual, limit, who
                        ),
                    }
                }
            };
            budget_outcomes.push(BudgetCheckOutcome {
                function_name: m.name.clone(),
                resource: "max_allocs".to_string(),
                limit,
                verdict,
            });
        }
        if let Some(limit) = spec.max_steps {
            let verdict = match m.worst_case_steps {
                Some(actual) if actual <= limit => BudgetVerdict::Proved {
                    actual_bound: actual,
                    limit,
                },
                actual => BudgetVerdict::Exceeded {
                    actual_bound: actual,
                    limit,
                    reason: match actual {
                        Some(a) => format!("worst-case static steps {a} exceeds max steps {limit}"),
                        None => format!(
                            "cannot prove static step bound <= {limit} (unbounded loop or recursion)"
                        ),
                    },
                },
            };
            budget_outcomes.push(BudgetCheckOutcome {
                function_name: m.name.clone(),
                resource: "max_steps".to_string(),
                limit,
                verdict,
            });
        }
        if let Some(limit) = spec.max_stack_depth {
            let verdict = match m.max_call_depth {
                Some(actual) if actual <= limit => BudgetVerdict::Proved {
                    actual_bound: actual,
                    limit,
                },
                actual => BudgetVerdict::Exceeded {
                    actual_bound: actual,
                    limit,
                    reason: match actual {
                        Some(a) => {
                            format!("call stack depth {a} exceeds max stack depth {limit}")
                        }
                        None => format!(
                            "cannot prove bounded call stack <= {limit} (non-tail recursion or indirect call)"
                        ),
                    },
                },
            };
            budget_outcomes.push(BudgetCheckOutcome {
                function_name: m.name.clone(),
                resource: "max_stack".to_string(),
                limit,
                verdict,
            });
        }
    }

    StaticProfileReport {
        project_name: ir.project_name.clone(),
        functions,
        total_eliminated_checks: opt_report.eliminated_checks.len(),
        total_branches_pruned: opt_report.branches_pruned,
        total_functions_inlined: opt_report.functions_inlined,
        total_remaining_traps,
        zero_alloc_functions,
        budget_outcomes,
    }
}

pub fn format_static_profile(report: &StaticProfileReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Clarity Static Proof & Resource Profile: '{}'",
        report.project_name
    );
    let _ = writeln!(
        out,
        "  Checks eliminated by dvc4: {} | Branches pruned: {} | Inlined: {} | Remaining traps: {} | Zero-alloc fns: {}/{}",
        report.total_eliminated_checks,
        report.total_branches_pruned,
        report.total_functions_inlined,
        report.total_remaining_traps,
        report.zero_alloc_functions,
        report.functions.len()
    );
    let _ = writeln!(
        out,
        "  {:<26} {:>6} {:>9} {:>10} {:>7} {:>7} {:>8}",
        "Function", "IR", "Allocs", "Steps", "Stack", "Traps", "Memory"
    );
    for f in &report.functions {
        let allocs = f
            .transitive_allocs
            .map(|n| n.to_string())
            .unwrap_or_else(|| "unbounded".to_string());
        let steps = f
            .worst_case_steps
            .map(|n| n.to_string())
            .unwrap_or_else(|| "unbounded".to_string());
        let stack = if f.is_tail_recursive_constant_stack {
            "O(1) TCO".to_string()
        } else {
            f.max_call_depth
                .map(|n| n.to_string())
                .unwrap_or_else(|| "unbounded".to_string())
        };
        let traps = f.remaining_div_checks + f.remaining_bounds_checks + f.remaining_traps;
        let mem = if f.is_zero_alloc {
            "ZERO-ALLOC"
        } else if f.is_arena_reclaimable {
            "O(1)-ARENA"
        } else {
            "GC-HEAP"
        };
        let _ = writeln!(
            out,
            "  {:<26} {:>6} {:>9} {:>10} {:>7} {:>7} {:>10}",
            f.name, f.instruction_count, allocs, steps, stack, traps, mem
        );
    }
    if !report.budget_outcomes.is_empty() {
        let _ = writeln!(out, "  Static Resource Budgets (zero runtime overhead):");
        for b in &report.budget_outcomes {
            match &b.verdict {
                BudgetVerdict::Proved {
                    actual_bound,
                    limit,
                } => {
                    let _ = writeln!(
                        out,
                        "    [PROVED] {} {}: bound {} <= limit {}",
                        b.function_name, b.resource, actual_bound, limit
                    );
                }
                BudgetVerdict::Exceeded { reason, .. } => {
                    let _ = writeln!(
                        out,
                        "    [EXCEEDED] {} {}: {}",
                        b.function_name, b.resource, reason
                    );
                }
            }
        }
    }
    out
}

fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn format_static_profile_json(report: &StaticProfileReport) -> String {
    let fns: Vec<String> = report
        .functions
        .iter()
        .map(|f| {
            format!(
                "{{\"name\":{},\"pure\":{},\"irInsts\":{},\"zeroAlloc\":{},\"arenaReclaimable\":{},\"tailRecursiveO1\":{},\"remainingTraps\":{}}}",
                json_esc(&f.name),
                f.is_pure,
                f.instruction_count,
                f.is_zero_alloc,
                f.is_arena_reclaimable,
                f.is_tail_recursive_constant_stack,
                f.remaining_div_checks + f.remaining_bounds_checks + f.remaining_traps
            )
        })
        .collect();
    let budgets: Vec<String> = report
        .budget_outcomes
        .iter()
        .map(|b| match &b.verdict {
            BudgetVerdict::Proved {
                actual_bound,
                limit,
            } => format!(
                "{{\"function\":{},\"resource\":{},\"status\":\"proved\",\"actual\":{},\"limit\":{}}}",
                json_esc(&b.function_name),
                json_esc(&b.resource),
                actual_bound,
                limit
            ),
            BudgetVerdict::Exceeded { limit, reason, .. } => format!(
                "{{\"function\":{},\"resource\":{},\"status\":\"exceeded\",\"limit\":{},\"reason\":{}}}",
                json_esc(&b.function_name),
                json_esc(&b.resource),
                limit,
                json_esc(reason)
            ),
        })
        .collect();
    format!(
        "{{\"project\":{},\"ok\":{},\"eliminatedChecks\":{},\"branchesPruned\":{},\"functionsInlined\":{},\"remainingTraps\":{},\"zeroAllocFunctions\":{},\"functions\":[{}],\"budgets\":[{}]}}",
        json_esc(&report.project_name),
        !report.has_budget_failures(),
        report.total_eliminated_checks,
        report.total_branches_pruned,
        report.total_functions_inlined,
        report.total_remaining_traps,
        report.zero_alloc_functions,
        fns.join(","),
        budgets.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Target;
    use crate::formal::smt::SolverMode;

    #[test]
    fn static_budgets_prove_zero_alloc_sroa_steps_and_tco_stack() {
        let src = r#"
record Pair {
    a: Integer,
    b: Integer
}

pure function sroaSum(x: Integer) returns Integer {
    let p = Pair { a: x, b: x + 1 }
    return p.a + p.b
}

pure function countedTen() returns Integer {
    var acc = 0
    var i = 0
    while i < 10 {
        set acc to acc + i
        set i to i + 1
    }
    return acc
}

pure function tailSum(n: Integer, acc: Integer) returns Integer {
    if n <= 0 {
        return acc
    }
    return tailSum(n - 1, acc + n)
}

function escapingList(x: Integer) returns List of Integer {
    return [x, x + 1, x + 2]
}

function main() {
    print("{sroaSum(5)} {countedTen()} {tailSum(10, 0)}")
}
"#;
        let (_, program) = crate::compile_source("budget.clarity", src, &[Target::Rust]).unwrap();
        let mut ir = crate::ir::lower_program(&program).unwrap();
        let opt = crate::ir::opt::optimize_program(&mut ir, SolverMode::Builtin);

        let mut budgets = BTreeMap::new();
        budgets.insert(
            "sroaSum".to_string(),
            BudgetSpec {
                max_allocs: Some(0),
                max_steps: Some(25),
                max_stack_depth: Some(1),
            },
        );
        budgets.insert(
            "countedTen".to_string(),
            BudgetSpec {
                max_allocs: Some(0),
                max_steps: Some(300),
                max_stack_depth: Some(1),
            },
        );
        budgets.insert(
            "tailSum".to_string(),
            BudgetSpec {
                max_allocs: Some(0),
                max_steps: None,
                max_stack_depth: Some(1),
            },
        );

        let report = analyze_ir_profile(&ir, &opt, &budgets);
        assert!(
            !report.has_budget_failures(),
            "expected all static budgets to prove:\n{}",
            format_static_profile(&report)
        );
        assert_eq!(report.budgets_proved_count(), 8);

        // Negative control: asserting max_allocs: 0 on escapingList MUST fail statically!
        let mut fail_budgets = BTreeMap::new();
        fail_budgets.insert(
            "escapingList".to_string(),
            BudgetSpec {
                max_allocs: Some(0),
                max_steps: None,
                max_stack_depth: None,
            },
        );
        let fail_report = analyze_ir_profile(&ir, &opt, &fail_budgets);
        assert!(fail_report.has_budget_failures());
    }
}
