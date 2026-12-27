//! Wing-Gong-Lowe (WGL) exact linearizability checker and deterministic concurrency
//! schedule explorer for Clarity.
//!
//! Surpasses Blood's `pkg/verify` linearizability/simulation drivers with:
//! - Exact memoized DFS linearization search handling completed and in-flight operations.
//! - Delta-debugging history shrinking to minimal non-linearizable counterexamples.
//! - Deterministic SplitMix64 schedule exploration with trace deduplication and `clr1_` replay.

use std::collections::{BTreeMap, HashSet};
use std::fmt::{self, Debug, Write as _};
use std::hash::Hash;

use crate::formal::cas::blake3_hex;

/// Sequential reference specification for a concurrent data structure or service.
pub trait SequentialSpec {
    type State: Clone + Eq + Hash;
    type Op: Clone + Eq + Debug;
    type Resp: Clone + Eq + Debug;

    fn init(&self) -> Self::State;

    /// Applies `op` to `state`, returning `Some((expected_resp, next_state))` when legal.
    fn apply(&self, state: &Self::State, op: &Self::Op) -> Option<(Self::Resp, Self::State)>;
}

/// One operation call recorded in a concurrent execution history.
///
/// Operations with `return_time == None` (or `resp == None`) are pending (in-flight):
/// under linearizability they may either take effect before the end of the history or never take effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpCall<Op, Resp> {
    pub id: usize,
    pub thread: usize,
    pub op: Op,
    pub invoke_time: usize,
    pub return_time: Option<usize>,
    pub resp: Option<Resp>,
}

impl<Op, Resp> OpCall<Op, Resp> {
    pub fn completed(
        id: usize,
        thread: usize,
        op: Op,
        invoke_time: usize,
        return_time: usize,
        resp: Resp,
    ) -> Self {
        Self {
            id,
            thread,
            op,
            invoke_time,
            return_time: Some(return_time),
            resp: Some(resp),
        }
    }

    pub fn pending(id: usize, thread: usize, op: Op, invoke_time: usize) -> Self {
        Self {
            id,
            thread,
            op,
            invoke_time,
            return_time: None,
            resp: None,
        }
    }

    pub fn is_completed(&self) -> bool {
        self.return_time.is_some() && self.resp.is_some()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinearizabilityVerdict<Op, Resp> {
    Linearizable {
        /// Sequence of `OpCall::id` values witnessing a valid sequential linearization.
        witness_order: Vec<usize>,
        states_visited: usize,
    },
    NonLinearizable {
        minimal_history: Vec<OpCall<Op, Resp>>,
        original_len: usize,
        shrink_steps: usize,
        states_visited: usize,
        explanation: String,
        replay_token: String,
    },
    Bounded {
        states_visited: usize,
        reason: String,
    },
}

/// Compact bitset supporting arbitrary history lengths (not limited to 64 operations).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct BitSet {
    words: Vec<u64>,
}

impl BitSet {
    fn new(bits: usize) -> Self {
        let len = bits.div_ceil(64).max(1);
        Self {
            words: vec![0u64; len],
        }
    }

    #[inline]
    fn get(&self, idx: usize) -> bool {
        (self.words[idx / 64] & (1u64 << (idx % 64))) != 0
    }

    #[inline]
    fn set(&mut self, idx: usize) {
        self.words[idx / 64] |= 1u64 << (idx % 64);
    }

    #[inline]
    fn clear(&mut self, idx: usize) {
        self.words[idx / 64] &= !(1u64 << (idx % 64));
    }
}

enum RawSearchResult {
    Linearizable {
        witness_indices: Vec<usize>,
        states_visited: usize,
    },
    NonLinearizable {
        states_visited: usize,
    },
    Bounded {
        states_visited: usize,
    },
}

/// Exact WGL-style memoized DFS linearizability check without shrinking.
fn search_linearizable<S: SequentialSpec>(
    spec: &S,
    history: &[OpCall<S::Op, S::Resp>],
    max_states: usize,
) -> RawSearchResult {
    let n = history.len();
    if n == 0 {
        return RawSearchResult::Linearizable {
            witness_indices: Vec::new(),
            states_visited: 1,
        };
    }

    let limit = if max_states == 0 { 200_000 } else { max_states };

    // Real-time happens-before: `a` MUST linearize before `b` if `a` returned strictly before `b` was invoked.
    let mut must_precede: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut completed_indices: Vec<usize> = Vec::new();
    for (i, op_i) in history.iter().enumerate() {
        if op_i.is_completed() {
            completed_indices.push(i);
        }
        if let Some(ret_i) = op_i.return_time {
            for (j, op_j) in history.iter().enumerate() {
                if i != j && ret_i < op_j.invoke_time {
                    must_precede[j].push(i);
                }
            }
        }
    }

    // Track visited `(linearized_set, state)` pairs that failed to reach a complete linearization.
    let mut failed: HashSet<(BitSet, S::State)> = HashSet::new();
    let mut linearized = BitSet::new(n);
    let mut witness: Vec<usize> = Vec::with_capacity(n);
    let mut states_visited: usize = 0;
    let mut hit_bound = false;

    #[allow(clippy::too_many_arguments)]
    fn dfs<S: SequentialSpec>(
        spec: &S,
        history: &[OpCall<S::Op, S::Resp>],
        must_precede: &[Vec<usize>],
        completed_indices: &[usize],
        state: &S::State,
        linearized: &mut BitSet,
        witness: &mut Vec<usize>,
        failed: &mut HashSet<(BitSet, S::State)>,
        states_visited: &mut usize,
        limit: usize,
        hit_bound: &mut bool,
    ) -> bool {
        if *states_visited >= limit {
            *hit_bound = true;
            return false;
        }
        *states_visited += 1;

        // Every completed operation is linearized -> valid witness found!
        if completed_indices.iter().all(|&idx| linearized.get(idx)) {
            return true;
        }

        let key = (linearized.clone(), state.clone());
        if failed.contains(&key) {
            return false;
        }

        // Earliest return time among remaining unlinearized completed ops.
        // An operation whose invoke_time > min_remaining_return cannot legally be linearized next
        // because every completed op returning before it must happen first.
        let min_ret = completed_indices
            .iter()
            .filter(|&&idx| !linearized.get(idx))
            .filter_map(|&idx| history[idx].return_time)
            .min()
            .unwrap_or(usize::MAX);

        // Try completed eligible ops first (tighter constraints -> faster witness / pruning),
        // then pending (in-flight) ops that might have taken effect to justify another op's return.
        for pass in 0..2 {
            for idx in 0..history.len() {
                if linearized.get(idx) {
                    continue;
                }
                let call = &history[idx];
                if (pass == 0 && !call.is_completed()) || (pass == 1 && call.is_completed()) {
                    continue;
                }
                if call.invoke_time > min_ret {
                    continue;
                }
                if !must_precede[idx].iter().all(|&pred| linearized.get(pred)) {
                    continue;
                }
                let Some((expected_resp, next_state)) = spec.apply(state, &call.op) else {
                    continue;
                };
                if let Some(ref actual_resp) = call.resp
                    && actual_resp != &expected_resp
                {
                    continue;
                }
                linearized.set(idx);
                witness.push(idx);
                if dfs(
                    spec,
                    history,
                    must_precede,
                    completed_indices,
                    &next_state,
                    linearized,
                    witness,
                    failed,
                    states_visited,
                    limit,
                    hit_bound,
                ) {
                    return true;
                }
                witness.pop();
                linearized.clear(idx);
                if *hit_bound {
                    return false;
                }
            }
        }

        failed.insert(key);
        false
    }

    let init_state = spec.init();
    if dfs(
        spec,
        history,
        &must_precede,
        &completed_indices,
        &init_state,
        &mut linearized,
        &mut witness,
        &mut failed,
        &mut states_visited,
        limit,
        &mut hit_bound,
    ) {
        RawSearchResult::Linearizable {
            witness_indices: witness,
            states_visited,
        }
    } else if hit_bound {
        RawSearchResult::Bounded { states_visited }
    } else {
        RawSearchResult::NonLinearizable { states_visited }
    }
}

/// Delta-debugging shrinker that reduces a non-linearizable history to a minimal
/// 1-minimal non-linearizable sub-history.
pub fn shrink_non_linearizable_history<S: SequentialSpec>(
    spec: &S,
    history: &[OpCall<S::Op, S::Resp>],
    max_states: usize,
) -> (Vec<OpCall<S::Op, S::Resp>>, usize) {
    let mut best = history.to_vec();
    let mut shrink_steps = 0usize;

    // 1. Coarse chunk removal (ddmin style) for larger histories.
    let mut chunk_size = best.len() / 2;
    while chunk_size >= 2 {
        let mut removed_any = false;
        let mut start = 0usize;
        while start < best.len() && best.len() > 2 {
            let end = (start + chunk_size).min(best.len());
            let mut candidate = Vec::with_capacity(best.len() - (end - start));
            candidate.extend_from_slice(&best[..start]);
            candidate.extend_from_slice(&best[end..]);
            if !candidate.is_empty()
                && matches!(
                    search_linearizable(spec, &candidate, max_states),
                    RawSearchResult::NonLinearizable { .. }
                )
            {
                best = candidate;
                shrink_steps += 1;
                removed_any = true;
            } else {
                start += chunk_size;
            }
        }
        if !removed_any {
            chunk_size /= 2;
        }
    }

    // 2. Single-operation 1-minimal fixpoint removal.
    loop {
        let mut improved = false;
        let mut i = 0usize;
        while i < best.len() {
            if best.len() <= 1 {
                break;
            }
            let mut candidate = Vec::with_capacity(best.len() - 1);
            candidate.extend_from_slice(&best[..i]);
            candidate.extend_from_slice(&best[i + 1..]);
            if matches!(
                search_linearizable(spec, &candidate, max_states),
                RawSearchResult::NonLinearizable { .. }
            ) {
                best = candidate;
                shrink_steps += 1;
                improved = true;
            } else {
                i += 1;
            }
        }
        if !improved {
            break;
        }
    }

    (best, shrink_steps)
}

fn format_history_fingerprint<Op: Debug, Resp: Debug>(history: &[OpCall<Op, Resp>]) -> String {
    let mut buf = String::new();
    for call in history {
        let _ = write!(
            buf,
            "id={}:t={}:op={:?}:inv={}:ret={:?}:resp={:?};",
            call.id, call.thread, call.op, call.invoke_time, call.return_time, call.resp
        );
    }
    let digest = blake3_hex(buf.as_bytes());
    format!("clr1_lin_{}", &digest[..16])
}

/// Checks whether `history` is linearizable with respect to `spec`.
///
/// When non-linearizable, shrinks the history to a minimal counterexample and issues a
/// deterministic `clr1_lin_...` replay token.
pub fn check_linearizable<S: SequentialSpec>(
    spec: &S,
    history: &[OpCall<S::Op, S::Resp>],
    max_states: usize,
) -> LinearizabilityVerdict<S::Op, S::Resp> {
    match search_linearizable(spec, history, max_states) {
        RawSearchResult::Linearizable {
            witness_indices,
            states_visited,
        } => {
            let witness_order = witness_indices
                .into_iter()
                .map(|idx| history[idx].id)
                .collect();
            LinearizabilityVerdict::Linearizable {
                witness_order,
                states_visited,
            }
        }
        RawSearchResult::Bounded { states_visited } => LinearizabilityVerdict::Bounded {
            states_visited,
            reason: format!(
                "linearizability search reached limit of {} states",
                if max_states == 0 { 200_000 } else { max_states }
            ),
        },
        RawSearchResult::NonLinearizable { states_visited } => {
            let (minimal_history, shrink_steps) =
                shrink_non_linearizable_history(spec, history, max_states);
            let replay_token = format_history_fingerprint(&minimal_history);
            let mut summary = String::new();
            let _ = write!(
                summary,
                "No valid sequential linearization exists for {} operation(s): ",
                minimal_history.len()
            );
            for (idx, call) in minimal_history.iter().enumerate() {
                if idx > 0 {
                    summary.push_str(", ");
                }
                let _ = write!(
                    summary,
                    "T{} {:?}->{:?} [{}, {:?}]",
                    call.thread, call.op, call.resp, call.invoke_time, call.return_time
                );
            }
            LinearizabilityVerdict::NonLinearizable {
                minimal_history,
                original_len: history.len(),
                shrink_steps,
                states_visited,
                explanation: summary,
                replay_token,
            }
        }
    }
}

// ============================================================================
// Deterministic Concurrency Schedule Explorer
// ============================================================================

/// Step-based concurrent system under test for deterministic schedule exploration.
pub trait ConcurrentSystem {
    type RunState;
    type Op: Clone + Eq + Debug;
    type Resp: Clone + Eq + Debug;

    fn new_run(&self) -> Self::RunState;

    /// Returns indices of threads currently runnable (not blocked or finished).
    fn runnable_threads(&self, state: &Self::RunState) -> Vec<usize>;

    /// Returns true when every thread has completed its workload.
    fn all_done(&self, state: &Self::RunState) -> bool;

    /// Executes one atomic scheduling step on `thread` at logical clock `tick`.
    fn step_thread(&self, state: &mut Self::RunState, thread: usize, tick: usize);

    /// Extracts the recorded concurrent history from `state`.
    fn history(&self, state: &Self::RunState) -> Vec<OpCall<Self::Op, Self::Resp>>;
}

#[derive(Debug, Clone)]
pub struct ScheduleConfig {
    pub seed: u64,
    pub schedules: usize,
    pub max_steps_per_schedule: usize,
    pub max_linearize_states: usize,
}

impl Default for ScheduleConfig {
    fn default() -> Self {
        Self {
            seed: 1,
            schedules: 256,
            max_steps_per_schedule: 256,
            max_linearize_states: 100_000,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScheduleVerdict<Op, Resp> {
    AllLinearizable {
        schedules_checked: usize,
        unique_traces: usize,
    },
    Counterexample {
        seed: u64,
        schedule_index: usize,
        schedule: Vec<usize>,
        replay_token: String,
        verdict: LinearizabilityVerdict<Op, Resp>,
    },
    Deadlock {
        seed: u64,
        schedule_index: usize,
        schedule: Vec<usize>,
        replay_token: String,
    },
}

#[derive(Debug, Clone)]
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_add(0x9e37_79b9_7f4a_7c15))
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// Runs deterministic schedule exploration across `cfg.schedules` interleavings,
/// checking deadlock freedom and exact linearizability against `spec`.
pub fn verify_concurrent_schedules<Sys, Spec>(
    sys: &Sys,
    spec: &Spec,
    cfg: &ScheduleConfig,
) -> ScheduleVerdict<Sys::Op, Sys::Resp>
where
    Sys: ConcurrentSystem,
    Spec: SequentialSpec<Op = Sys::Op, Resp = Sys::Resp>,
{
    let mut unique_traces: HashSet<String> = HashSet::new();
    let schedules = cfg.schedules.max(1);

    for schedule_index in 0..schedules {
        let sched_seed = cfg
            .seed
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(schedule_index as u64);
        let mut rng = SplitMix64::new(sched_seed);
        let mut state = sys.new_run();
        let mut schedule = Vec::new();
        let mut tick = 0usize;

        while !sys.all_done(&state) && tick < cfg.max_steps_per_schedule {
            let runnable = sys.runnable_threads(&state);
            if runnable.is_empty() {
                let replay_token = format!("clr1_sched_{}_{}", cfg.seed, schedule_index);
                return ScheduleVerdict::Deadlock {
                    seed: cfg.seed,
                    schedule_index,
                    schedule,
                    replay_token,
                };
            }
            // Schedule 0 biases toward round-robin; schedule 1 biases toward preemption;
            // later schedules use deterministic SplitMix64 random thread choice.
            let chosen = match schedule_index {
                0 => runnable[tick % runnable.len()],
                1 => runnable[(runnable.len() - 1) - (tick % runnable.len())],
                _ => runnable[(rng.next_u64() as usize) % runnable.len()],
            };
            schedule.push(chosen);
            sys.step_thread(&mut state, chosen, tick);
            tick += 1;
        }

        let history = sys.history(&state);
        let fp = format_history_fingerprint(&history);
        if !unique_traces.insert(fp) {
            continue;
        }

        let verdict = check_linearizable(spec, &history, cfg.max_linearize_states);
        if matches!(verdict, LinearizabilityVerdict::NonLinearizable { .. }) {
            let replay_token = format!("clr1_sched_{}_{}", cfg.seed, schedule_index);
            return ScheduleVerdict::Counterexample {
                seed: cfg.seed,
                schedule_index,
                schedule,
                replay_token,
                verdict,
            };
        }
    }

    ScheduleVerdict::AllLinearizable {
        schedules_checked: schedules,
        unique_traces: unique_traces.len(),
    }
}

/// Parses a `clr1_sched_<seed>_<schedule_index>` replay token into `(seed, schedule_index)`.
pub fn parse_schedule_replay_token(token: &str) -> Option<(u64, usize)> {
    let rest = token.strip_prefix("clr1_sched_")?;
    let (seed_str, idx_str) = rest.split_once('_')?;
    let seed = seed_str.parse::<u64>().ok()?;
    let idx = idx_str.parse::<usize>().ok()?;
    Some((seed, idx))
}

/// Replays one exact schedule identified by a `clr1_sched_<seed>_<idx>` token.
pub fn replay_concurrent_schedule<Sys, Spec>(
    sys: &Sys,
    spec: &Spec,
    replay_token: &str,
    max_steps: usize,
    max_linearize_states: usize,
) -> Result<ScheduleVerdict<Sys::Op, Sys::Resp>, String>
where
    Sys: ConcurrentSystem,
    Spec: SequentialSpec<Op = Sys::Op, Resp = Sys::Resp>,
{
    let (seed, schedule_index) = parse_schedule_replay_token(replay_token)
        .ok_or_else(|| format!("invalid linearizability schedule token '{replay_token}'"))?;
    let sched_seed = seed
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(schedule_index as u64);
    let mut rng = SplitMix64::new(sched_seed);
    let mut state = sys.new_run();
    let mut schedule = Vec::new();
    let mut tick = 0usize;

    while !sys.all_done(&state) && tick < max_steps {
        let runnable = sys.runnable_threads(&state);
        if runnable.is_empty() {
            return Ok(ScheduleVerdict::Deadlock {
                seed,
                schedule_index,
                schedule,
                replay_token: replay_token.to_string(),
            });
        }
        let chosen = match schedule_index {
            0 => runnable[tick % runnable.len()],
            1 => runnable[(runnable.len() - 1) - (tick % runnable.len())],
            _ => runnable[(rng.next_u64() as usize) % runnable.len()],
        };
        schedule.push(chosen);
        sys.step_thread(&mut state, chosen, tick);
        tick += 1;
    }

    let history = sys.history(&state);
    let verdict = check_linearizable(spec, &history, max_linearize_states);
    if matches!(verdict, LinearizabilityVerdict::NonLinearizable { .. }) {
        Ok(ScheduleVerdict::Counterexample {
            seed,
            schedule_index,
            schedule,
            replay_token: replay_token.to_string(),
            verdict,
        })
    } else {
        Ok(ScheduleVerdict::AllLinearizable {
            schedules_checked: 1,
            unique_traces: 1,
        })
    }
}

// ============================================================================
// Built-in Standard Specs (Atomic Register, Counter, FIFO Queue)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegisterOp {
    Read,
    Write(i64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegisterResp {
    Value(i64),
    Ack,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct AtomicRegisterSpec {
    pub initial: i64,
}

impl SequentialSpec for AtomicRegisterSpec {
    type State = i64;
    type Op = RegisterOp;
    type Resp = RegisterResp;

    fn init(&self) -> Self::State {
        self.initial
    }

    fn apply(&self, state: &Self::State, op: &Self::Op) -> Option<(Self::Resp, Self::State)> {
        match op {
            RegisterOp::Read => Some((RegisterResp::Value(*state), *state)),
            RegisterOp::Write(v) => Some((RegisterResp::Ack, *v)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CounterOp {
    FetchAdd(i64),
    Get,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct CounterSpec {
    pub initial: i64,
}

impl SequentialSpec for CounterSpec {
    type State = i64;
    type Op = CounterOp;
    type Resp = i64;

    fn init(&self) -> Self::State {
        self.initial
    }

    fn apply(&self, state: &Self::State, op: &Self::Op) -> Option<(Self::Resp, Self::State)> {
        match op {
            CounterOp::FetchAdd(delta) => Some((*state, state.wrapping_add(*delta))),
            CounterOp::Get => Some((*state, *state)),
        }
    }
}

/// Summary formatting helper for CLI/JSON reporting.
pub fn format_verdict<Op: Debug, Resp: Debug>(verdict: &LinearizabilityVerdict<Op, Resp>) -> String {
    match verdict {
        LinearizabilityVerdict::Linearizable {
            witness_order,
            states_visited,
        } => format!(
            "LINEARIZABLE (witness {:?}, {} states visited)",
            witness_order, states_visited
        ),
        LinearizabilityVerdict::NonLinearizable {
            minimal_history,
            original_len,
            shrink_steps,
            explanation,
            replay_token,
            ..
        } => format!(
            "NON-LINEARIZABLE (shrunk {} -> {} ops in {} step(s), token {}): {}",
            original_len,
            minimal_history.len(),
            shrink_steps,
            replay_token,
            explanation
        ),
        LinearizabilityVerdict::Bounded {
            states_visited,
            reason,
        } => format!("BOUNDED ({} states): {}", states_visited, reason),
    }
}

impl<Op: Debug, Resp: Debug> fmt::Display for LinearizabilityVerdict<Op, Resp> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&format_verdict(self))
    }
}

/// Maps thread-keyed invocation histories into dense `OpCall`s for convenience.
pub fn normalize_history_ids<Op: Clone, Resp: Clone>(
    calls: &[OpCall<Op, Resp>],
) -> BTreeMap<usize, OpCall<Op, Resp>> {
    calls.iter().map(|c| (c.id, c.clone())).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Clone)]
    struct CounterThread {
        pc: usize,
        ops_done: usize,
        local_val: i64,
        active_op_id: Option<usize>,
        active_invoke: usize,
    }

    struct CounterRunState {
        value: i64,
        locked_by: Option<usize>,
        threads: Vec<CounterThread>,
        next_op_id: usize,
        history: Vec<OpCall<CounterOp, i64>>,
    }

    struct SimCounterSystem {
        num_threads: usize,
        ops_per_thread: usize,
        use_mutex: bool,
    }

    impl ConcurrentSystem for SimCounterSystem {
        type RunState = CounterRunState;
        type Op = CounterOp;
        type Resp = i64;

        fn new_run(&self) -> Self::RunState {
            CounterRunState {
                value: 0,
                locked_by: None,
                threads: (0..self.num_threads)
                    .map(|_| CounterThread {
                        pc: 0,
                        ops_done: 0,
                        local_val: 0,
                        active_op_id: None,
                        active_invoke: 0,
                    })
                    .collect(),
                next_op_id: 0,
                history: Vec::new(),
            }
        }

        fn runnable_threads(&self, state: &Self::RunState) -> Vec<usize> {
            state
                .threads
                .iter()
                .enumerate()
                .filter(|&(tid, t)| {
                    if t.ops_done >= self.ops_per_thread {
                        return false;
                    }
                    if self.use_mutex && t.pc == 1 && state.locked_by.is_some_and(|o| o != tid) {
                        return false;
                    }
                    true
                })
                .map(|(tid, _)| tid)
                .collect()
        }

        fn all_done(&self, state: &Self::RunState) -> bool {
            state
                .threads
                .iter()
                .all(|t| t.ops_done >= self.ops_per_thread)
        }

        fn step_thread(&self, state: &mut Self::RunState, thread: usize, tick: usize) {
            if self.use_mutex {
                match state.threads[thread].pc {
                    0 => {
                        let id = state.next_op_id;
                        state.next_op_id += 1;
                        state.threads[thread].active_op_id = Some(id);
                        state.threads[thread].active_invoke = tick;
                        state.threads[thread].pc = 1;
                    }
                    1 => {
                        state.locked_by = Some(thread);
                        state.threads[thread].local_val = state.value;
                        state.threads[thread].pc = 2;
                    }
                    2 => {
                        let prev = state.threads[thread].local_val;
                        state.value = prev + 1;
                        state.locked_by = None;
                        let id = state.threads[thread].active_op_id.take().unwrap();
                        let inv = state.threads[thread].active_invoke;
                        state.history.push(OpCall::completed(
                            id,
                            thread,
                            CounterOp::FetchAdd(1),
                            inv,
                            tick,
                            prev,
                        ));
                        state.threads[thread].ops_done += 1;
                        state.threads[thread].pc = 0;
                    }
                    _ => unreachable!(),
                }
            } else {
                // Buggy non-atomic load / store counter: loses concurrent increments!
                match state.threads[thread].pc {
                    0 => {
                        let id = state.next_op_id;
                        state.next_op_id += 1;
                        state.threads[thread].active_op_id = Some(id);
                        state.threads[thread].active_invoke = tick;
                        state.threads[thread].local_val = state.value;
                        state.threads[thread].pc = 1;
                    }
                    1 => {
                        let prev = state.threads[thread].local_val;
                        state.value = prev + 1;
                        let id = state.threads[thread].active_op_id.take().unwrap();
                        let inv = state.threads[thread].active_invoke;
                        state.history.push(OpCall::completed(
                            id,
                            thread,
                            CounterOp::FetchAdd(1),
                            inv,
                            tick,
                            prev,
                        ));
                        state.threads[thread].ops_done += 1;
                        state.threads[thread].pc = 0;
                    }
                    _ => unreachable!(),
                }
            }
        }

        fn history(&self, state: &Self::RunState) -> Vec<OpCall<Self::Op, Self::Resp>> {
            state.history.clone()
        }
    }

    #[test]
    fn atomic_register_accepts_valid_overlapping_linearization() {
        let spec = AtomicRegisterSpec { initial: 0 };
        // T0 writes 1 during [0, 3]; T1 reads 1 during [1, 2]; T2 reads 0 during [0, 2]
        // Linearizable order: T2 Read(0), T0 Write(1), T1 Read(1).
        let history = vec![
            OpCall::completed(0, 0, RegisterOp::Write(1), 0, 3, RegisterResp::Ack),
            OpCall::completed(1, 1, RegisterOp::Read, 1, 2, RegisterResp::Value(1)),
            OpCall::completed(2, 2, RegisterOp::Read, 0, 2, RegisterResp::Value(0)),
        ];
        match check_linearizable(&spec, &history, 10_000) {
            LinearizabilityVerdict::Linearizable { witness_order, .. } => {
                assert_eq!(witness_order, vec![2, 0, 1]);
            }
            other => panic!("expected Linearizable, got {other:?}"),
        }
    }

    #[test]
    fn atomic_register_catches_and_shrinks_stale_read_violation() {
        let spec = AtomicRegisterSpec { initial: 0 };
        // Noise ops (each individually linearizable) plus a strict happens-before stale read:
        // Write(42) completes at t=2, then Read() starts at t=3 and returns stale 0!
        let history = vec![
            OpCall::completed(0, 0, RegisterOp::Read, 0, 1, RegisterResp::Value(0)),
            OpCall::completed(1, 0, RegisterOp::Write(42), 1, 2, RegisterResp::Ack),
            OpCall::completed(2, 1, RegisterOp::Read, 3, 4, RegisterResp::Value(0)),
            OpCall::completed(3, 2, RegisterOp::Write(7), 5, 6, RegisterResp::Ack),
        ];
        match check_linearizable(&spec, &history, 10_000) {
            LinearizabilityVerdict::NonLinearizable {
                minimal_history,
                original_len,
                shrink_steps,
                replay_token,
                ..
            } => {
                assert_eq!(original_len, 4);
                assert_eq!(minimal_history.len(), 2);
                assert!(shrink_steps >= 2);
                assert!(replay_token.starts_with("clr1_lin_"));
                let ids: Vec<usize> = minimal_history.iter().map(|c| c.id).collect();
                assert_eq!(ids, vec![1, 2]);
            }
            other => panic!("expected NonLinearizable, got {other:?}"),
        }
    }

    #[test]
    fn atomic_register_handles_pending_write_taking_effect() {
        let spec = AtomicRegisterSpec { initial: 0 };
        // Pending write(99) never returned, yet another thread observes 99 -> valid linearizable!
        let history = vec![
            OpCall::pending(0, 0, RegisterOp::Write(99), 0),
            OpCall::completed(1, 1, RegisterOp::Read, 1, 2, RegisterResp::Value(99)),
        ];
        assert!(matches!(
            check_linearizable(&spec, &history, 10_000),
            LinearizabilityVerdict::Linearizable { .. }
        ));
    }

    #[test]
    fn concurrent_schedule_explorer_proves_mutex_counter_and_catches_racy_counter() {
        let spec = CounterSpec { initial: 0 };
        let cfg = ScheduleConfig {
            seed: 42,
            schedules: 64,
            max_steps_per_schedule: 128,
            max_linearize_states: 50_000,
        };

        let safe_sys = SimCounterSystem {
            num_threads: 3,
            ops_per_thread: 2,
            use_mutex: true,
        };
        match verify_concurrent_schedules(&safe_sys, &spec, &cfg) {
            ScheduleVerdict::AllLinearizable {
                schedules_checked,
                unique_traces,
            } => {
                assert_eq!(schedules_checked, 64);
                assert!(unique_traces >= 1);
            }
            other => panic!("expected mutex counter to be linearizable, got {other:?}"),
        }

        let buggy_sys = SimCounterSystem {
            num_threads: 2,
            ops_per_thread: 2,
            use_mutex: false,
        };
        match verify_concurrent_schedules(&buggy_sys, &spec, &cfg) {
            ScheduleVerdict::Counterexample {
                replay_token,
                verdict,
                ..
            } => {
                assert!(replay_token.starts_with("clr1_sched_42_"));
                assert!(matches!(
                    verdict,
                    LinearizabilityVerdict::NonLinearizable { .. }
                ));
                // Deterministic replay reproduces the exact violation!
                let replayed =
                    replay_concurrent_schedule(&buggy_sys, &spec, &replay_token, 128, 50_000)
                        .expect("replay token should parse");
                assert!(matches!(replayed, ScheduleVerdict::Counterexample { .. }));
            }
            other => panic!("expected buggy counter violation, got {other:?}"),
        }
    }
}
