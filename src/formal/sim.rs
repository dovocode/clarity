//! Verified deterministic simulation and structured concurrency engine.
//!
//! A simulated run is a pure function of `(seed, step budget, disabled fault mask)` plus the static
//! `FaultConfig`. That gives three properties the rest of the module relies on:
//! - Any run is replayed exactly from a `clr1_sim_<seed>_<steps>_<mask>` token.
//! - Each injected fault has an index, so a shrinker can disable faults one subset at a time.
//! - Every trial history goes through the exact Wing-Gong-Lowe checker in `linearizability`.
//!
//! `simulate_clarity_model` applies the same idea to a declared Clarity `model`. Its tokens carry the
//! shrunk action sequence instead of a seed.
//!
//! No code iterates over a hash map, so hash order can never affect a run.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt::{self, Debug};
use std::rc::Rc;
use std::str::FromStr;

use crate::ast::{ModelFairness, UnaryOp};
use crate::diagnostics::Span;
use crate::formal::linearizability::{
    LinearizabilityVerdict, OpCall, SequentialSpec, check_linearizable,
};
use crate::formal::model::{
    ModelState, ModelValue, format_counterexample_trace, verify_single_model,
};
use crate::formal::model_engine::{CounterexampleTrace, ModelVerdict, TraceStep};
use crate::types::{
    CheckedExpr, CheckedExprKind, CheckedModel, CheckedModelProperty, CheckedModelPropertyKind,
    CheckedModelStateField, CheckedModelTransition, CheckedModule, CheckedProgram, CheckedStmt,
    CheckedStmtKind, Type,
};

// ============================================================================
// Virtual clock and PRNG
// ============================================================================

/// Virtual monotonic clock in milliseconds.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SimClock {
    now_ms: u64,
}

impl SimClock {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn now_ms(&self) -> u64 {
        self.now_ms
    }

    /// Moves the clock forward to `ms`. A time in the past leaves the clock unchanged.
    pub fn advance_to(&mut self, ms: u64) {
        self.now_ms = self.now_ms.max(ms);
    }
}

const GOLDEN_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;
const PPM: u64 = 1_000_000;

fn mix64(value: u64) -> u64 {
    let mut z = value;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn fold_digest(digest: u64, value: u64) -> u64 {
    mix64((digest ^ value).wrapping_add(GOLDEN_GAMMA))
}

/// Deterministic SplitMix64 generator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimRng {
    state: u64,
}

impl SimRng {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Independent generator for item `item` of `stream`.
    ///
    /// Drawing from one derived generator never shifts the values another one produces. Disabling
    /// a packet fault therefore does not reshuffle the crash schedule.
    pub fn derive(seed: u64, stream: u64, item: u64) -> Self {
        Self::new(fold_digest(fold_digest(seed, stream), item))
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(GOLDEN_GAMMA);
        mix64(self.state)
    }

    /// Value in `0..bound`. Returns 0 when `bound` is 0.
    pub fn gen_range(&mut self, bound: u64) -> u64 {
        ((u128::from(self.next_u64()) * u128::from(bound)) >> 64) as u64
    }

    /// True with probability `ppm` parts per million.
    pub fn chance(&mut self, ppm: u32) -> bool {
        self.gen_range(PPM) < u64::from(ppm)
    }

    fn between(&mut self, (low, high): (u64, u64)) -> u64 {
        low + self.gen_range(high - low + 1)
    }

    fn index(&mut self, len: usize) -> usize {
        self.gen_range(len as u64) as usize
    }
}

const STREAM_TRIAL: u64 = 1;
const STREAM_PACKET: u64 = 2;
const STREAM_NEMESIS: u64 = 3;
const STREAM_TORN_WRITE: u64 = 4;
const STREAM_TASK: u64 = 5;
const STREAM_SERVER: u64 = 6;
const STREAM_CLIENT: u64 = 7;
const STREAM_SAMPLE: u64 = 8;
const STREAM_MODEL: u64 = 9;

// ============================================================================
// Fault model and replay tokens
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub usize);

/// Fault rates. Packet rates apply once per send. Partition and crash rates apply once per
/// nemesis tick (every 10 virtual milliseconds). The torn write rate applies once per crash.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FaultConfig {
    pub drop_ppm: u32,
    pub duplicate_ppm: u32,
    pub min_latency_ms: u64,
    pub reorder_max_latency_ms: u64,
    pub partition_probability_ppm: u32,
    pub crash_probability_ppm: u32,
    pub torn_write_ppm: u32,
}

impl FaultConfig {
    /// A perfect network with a fixed 1 ms latency and no crashes.
    pub const fn fault_free() -> Self {
        Self {
            drop_ppm: 0,
            duplicate_ppm: 0,
            min_latency_ms: 1,
            reorder_max_latency_ms: 1,
            partition_probability_ppm: 0,
            crash_probability_ppm: 0,
            torn_write_ppm: 0,
        }
    }
}

impl Default for FaultConfig {
    fn default() -> Self {
        Self {
            drop_ppm: 30_000,
            duplicate_ppm: 30_000,
            min_latency_ms: 1,
            reorder_max_latency_ms: 12,
            partition_probability_ppm: 30_000,
            crash_probability_ppm: 30_000,
            torn_write_ppm: 500_000,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FaultEvent {
    DropPacket {
        seq: u64,
    },
    DuplicatePacket {
        seq: u64,
    },
    DelayPacket {
        seq: u64,
        latency_ms: u64,
    },
    Partition {
        a: NodeId,
        b: NodeId,
        at_ms: u64,
    },
    Heal {
        a: NodeId,
        b: NodeId,
        at_ms: u64,
    },
    CrashNode {
        node: NodeId,
        at_ms: u64,
    },
    RestartNode {
        node: NodeId,
        at_ms: u64,
    },
    TornWrite {
        node: NodeId,
        key: String,
        at_ms: u64,
    },
}

impl FaultEvent {
    pub fn kind(&self) -> &'static str {
        match self {
            Self::DropPacket { .. } => "drop",
            Self::DuplicatePacket { .. } => "duplicate",
            Self::DelayPacket { .. } => "delay",
            Self::Partition { .. } => "partition",
            Self::Heal { .. } => "heal",
            Self::CrashNode { .. } => "crash",
            Self::RestartNode { .. } => "restart",
            Self::TornWrite { .. } => "torn_write",
        }
    }
}

/// A fault that took effect. A recovery (`Heal`, `RestartNode`) carries the index of the fault it
/// ends, so disabling a fault also removes its recovery.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InjectedFault {
    pub index: usize,
    pub event: FaultEvent,
}

/// Set of disabled fault indices, encoded as one big-endian hexadecimal number.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct FaultMask {
    /// Four indices per digit, least significant digit first, without high zero digits.
    nibbles: Vec<u8>,
}

impl FaultMask {
    pub fn contains(&self, index: usize) -> bool {
        self.nibbles
            .get(index / 4)
            .is_some_and(|nibble| nibble & (1 << (index % 4)) != 0)
    }

    pub fn is_empty(&self) -> bool {
        self.nibbles.is_empty()
    }

    fn insert(&mut self, index: usize) {
        if self.nibbles.len() <= index / 4 {
            self.nibbles.resize(index / 4 + 1, 0);
        }
        self.nibbles[index / 4] |= 1 << (index % 4);
    }
}

impl FromIterator<usize> for FaultMask {
    fn from_iter<I: IntoIterator<Item = usize>>(indices: I) -> Self {
        let mut mask = Self::default();
        for index in indices {
            mask.insert(index);
        }
        mask
    }
}

impl fmt::Display for FaultMask {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_empty() {
            return f.write_str("0");
        }
        self.nibbles
            .iter()
            .rev()
            .try_for_each(|nibble| write!(f, "{nibble:x}"))
    }
}

/// Everything that identifies one run of a simulation under a fixed `FaultConfig`.
///
/// The text form is `clr1_sim_<seed_hex>_<steps>_<disabled_mask_hex>`. The token does not carry
/// the simulation or its `FaultConfig`, so replay it against the same ones.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimReplayToken {
    pub seed: u64,
    pub steps: usize,
    pub disabled: FaultMask,
}

const TOKEN_PREFIX: &str = "clr1_sim_";

impl SimReplayToken {
    pub fn encode(&self) -> String {
        format!(
            "{TOKEN_PREFIX}{:x}_{}_{}",
            self.seed, self.steps, self.disabled
        )
    }

    /// Parses a token. Only the exact text that `encode` produces is accepted.
    pub fn decode(text: &str) -> Result<Self, String> {
        Self::decode_fields(text)
            .filter(|token| token.encode() == text)
            .ok_or_else(|| format!("invalid simulation replay token '{text}'"))
    }

    fn decode_fields(text: &str) -> Option<Self> {
        let mut fields = text.strip_prefix(TOKEN_PREFIX)?.split('_');
        let seed = u64::from_str_radix(fields.next()?, 16).ok()?;
        let steps = fields.next()?.parse().ok()?;
        let mask = fields.next()?;
        let mut disabled = Vec::new();
        for (position, digit) in mask.chars().rev().enumerate() {
            let nibble = digit.to_digit(16)?;
            disabled.extend(
                (0..4)
                    .filter(|bit| nibble & (1 << bit) != 0)
                    .map(|bit| position * 4 + bit),
            );
        }
        Some(Self {
            seed,
            steps,
            disabled: disabled.into_iter().collect(),
        })
    }
}

impl fmt::Display for SimReplayToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.encode())
    }
}

impl FromStr for SimReplayToken {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, String> {
        Self::decode(text)
    }
}

/// Which of the faults that the seed requests take effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FaultSelection {
    /// All faults except the masked ones. Replay tokens use this form.
    AllExcept(FaultMask),
    /// Only the masked faults.
    Only(FaultMask),
    /// A deterministic sample. The shrinker uses it to look for sparse failing schedules.
    Sample {
        sample_seed: u64,
        keep_delays_ppm: u32,
        keep_others_ppm: u32,
    },
}

impl FaultSelection {
    pub fn all() -> Self {
        Self::AllExcept(FaultMask::default())
    }

    fn allows(&self, index: usize, event: &FaultEvent) -> bool {
        match self {
            Self::AllExcept(disabled) => !disabled.contains(index),
            Self::Only(enabled) => enabled.contains(index),
            Self::Sample {
                sample_seed,
                keep_delays_ppm,
                keep_others_ppm,
            } => {
                let keep_ppm = match event {
                    FaultEvent::DelayPacket { .. } => *keep_delays_ppm,
                    _ => *keep_others_ppm,
                };
                SimRng::derive(*sample_seed, STREAM_SAMPLE, index as u64).chance(keep_ppm)
            }
        }
    }
}

/// Numbers every fault the seed asks for and applies the selection.
#[derive(Debug, Clone)]
struct FaultInjector {
    selection: FaultSelection,
    requested: usize,
    disabled: FaultMask,
    injected: Vec<InjectedFault>,
}

impl FaultInjector {
    /// Returns the fault index when the fault takes effect, or `None` when it is disabled.
    fn inject(&mut self, event: FaultEvent) -> Option<usize> {
        let index = self.requested;
        self.requested += 1;
        if !self.selection.allows(index, &event) {
            self.disabled.insert(index);
            return None;
        }
        self.injected.push(InjectedFault { index, event });
        Some(index)
    }

    fn record_recovery(&mut self, index: usize, event: FaultEvent) {
        self.injected.push(InjectedFault { index, event });
    }
}

// ============================================================================
// Crash-consistent disk
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum PendingWrite {
    Put(Vec<u8>),
    Delete,
}

/// The one write that reached the disk only in part when a node crashed.
#[derive(Debug, Clone, PartialEq, Eq)]
struct TornWrite {
    key: String,
    surviving_bytes: Vec<u8>,
}

/// Key-value storage of one node. Writes stay in a volatile page cache until `fsync`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SimDisk {
    pending_writes: BTreeMap<String, PendingWrite>,
    durable: BTreeMap<String, Vec<u8>>,
}

impl SimDisk {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn write(&mut self, key: impl Into<String>, value: impl Into<Vec<u8>>) {
        self.pending_writes
            .insert(key.into(), PendingWrite::Put(value.into()));
    }

    pub fn delete(&mut self, key: impl Into<String>) {
        self.pending_writes.insert(key.into(), PendingWrite::Delete);
    }

    /// Reads the page cache first, then durable storage.
    pub fn read(&self, key: &str) -> Option<&[u8]> {
        match self.pending_writes.get(key) {
            Some(PendingWrite::Put(value)) => Some(value),
            Some(PendingWrite::Delete) => None,
            None => self.durable.get(key).map(Vec::as_slice),
        }
    }

    /// Keys visible to `read`, in order.
    pub fn keys(&self) -> Vec<String> {
        let known: BTreeSet<&String> = self
            .durable
            .keys()
            .chain(self.pending_writes.keys())
            .collect();
        known
            .into_iter()
            .filter(|key| self.read(key).is_some())
            .cloned()
            .collect()
    }

    pub fn has_pending_writes(&self) -> bool {
        !self.pending_writes.is_empty()
    }

    pub fn fsync(&mut self) {
        for (key, write) in std::mem::take(&mut self.pending_writes) {
            match write {
                PendingWrite::Put(value) => {
                    self.durable.insert(key, value);
                }
                PendingWrite::Delete => {
                    self.durable.remove(&key);
                }
            }
        }
    }

    /// Loses the page cache. With probability `torn_write_ppm`, one pending write leaves a
    /// truncated value in durable storage. Returns the key of that write.
    pub fn crash(&mut self, rng: &mut SimRng, torn_write_ppm: u32) -> Option<String> {
        let torn = self.plan_torn_write(rng, torn_write_ppm);
        let key = torn.as_ref().map(|torn| torn.key.clone());
        self.lose_page_cache(torn);
        key
    }

    fn plan_torn_write(&self, rng: &mut SimRng, torn_write_ppm: u32) -> Option<TornWrite> {
        if !rng.chance(torn_write_ppm) {
            return None;
        }
        let in_flight: Vec<(&String, &Vec<u8>)> = self
            .pending_writes
            .iter()
            .filter_map(|(key, write)| match write {
                PendingWrite::Put(value) if !value.is_empty() => Some((key, value)),
                PendingWrite::Put(_) | PendingWrite::Delete => None,
            })
            .collect();
        if in_flight.is_empty() {
            return None;
        }
        let (key, value) = in_flight[rng.index(in_flight.len())];
        Some(TornWrite {
            key: key.clone(),
            surviving_bytes: value[..rng.index(value.len())].to_vec(),
        })
    }

    fn lose_page_cache(&mut self, torn: Option<TornWrite>) {
        self.pending_writes.clear();
        if let Some(TornWrite {
            key,
            surviving_bytes,
        }) = torn
        {
            self.durable.insert(key, surviving_bytes);
        }
    }
}

// ============================================================================
// Fault-injecting network and event queue
// ============================================================================

const NEMESIS_INTERVAL_MS: u64 = 10;
const PARTITION_DURATION_MS: (u64, u64) = (50, 250);
const CRASH_DURATION_MS: (u64, u64) = (20, 150);

/// An event the simulated system must handle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimEvent<M, T> {
    Deliver { from: NodeId, to: NodeId, msg: M },
    Timer { node: NodeId, timer: T },
    Crashed { node: NodeId },
    Restarted { node: NodeId },
}

#[derive(Debug, Clone)]
enum Scheduled<M, T> {
    Packet {
        from: NodeId,
        to: NodeId,
        msg: M,
    },
    Timer {
        node: NodeId,
        incarnation: u64,
        timer: T,
    },
    NemesisTick,
    Heal {
        a: NodeId,
        b: NodeId,
        fault: usize,
    },
    Restart {
        node: NodeId,
        fault: usize,
    },
}

impl<M, T> Scheduled<M, T> {
    /// Whether this entry can still produce a `SimEvent`.
    fn is_work(&self) -> bool {
        !matches!(self, Self::NemesisTick | Self::Heal { .. })
    }
}

#[derive(Debug, Clone, Default)]
struct NodeStatus {
    crashed: bool,
    incarnation: u64,
}

/// Simulated network, timers, and nemesis behind one queue ordered by `(deliver_at_ms, seq_id)`.
#[derive(Debug, Clone)]
pub struct SimNet<M, T> {
    seed: u64,
    config: FaultConfig,
    clock: SimClock,
    queue: BTreeMap<(u64, u64), Scheduled<M, T>>,
    queued_work: usize,
    next_seq_id: u64,
    next_packet_seq: u64,
    nemesis_ticks: u64,
    disk_crashes: u64,
    nodes: Vec<NodeStatus>,
    faulty_nodes: usize,
    blocked_links: BTreeSet<(NodeId, NodeId)>,
    faults: FaultInjector,
    digest: u64,
}

impl<M: Clone, T> SimNet<M, T> {
    /// Creates a network of `nodes` nodes. The nemesis crashes and partitions only the first
    /// `faulty_nodes` of them. Packet faults apply to every link.
    pub fn new(
        seed: u64,
        config: FaultConfig,
        selection: FaultSelection,
        nodes: usize,
        faulty_nodes: usize,
    ) -> Self {
        let mut net = Self {
            seed,
            config,
            clock: SimClock::new(),
            queue: BTreeMap::new(),
            queued_work: 0,
            next_seq_id: 0,
            next_packet_seq: 0,
            nemesis_ticks: 0,
            disk_crashes: 0,
            nodes: vec![NodeStatus::default(); nodes],
            faulty_nodes: faulty_nodes.min(nodes),
            blocked_links: BTreeSet::new(),
            faults: FaultInjector {
                selection,
                requested: 0,
                disabled: FaultMask::default(),
                injected: Vec::new(),
            },
            digest: seed,
        };
        let nemesis_active =
            config.partition_probability_ppm > 0 || config.crash_probability_ppm > 0;
        if nemesis_active && net.faulty_nodes > 0 {
            net.schedule(NEMESIS_INTERVAL_MS, Scheduled::NemesisTick);
        }
        net
    }

    pub fn now_ms(&self) -> u64 {
        self.clock.now_ms()
    }

    pub fn is_crashed(&self, node: NodeId) -> bool {
        self.nodes[node.0].crashed
    }

    pub fn injected_faults(&self) -> &[InjectedFault] {
        &self.faults.injected
    }

    /// Indices of the faults that the seed requested and the selection suppressed.
    pub fn disabled_faults(&self) -> &FaultMask {
        &self.faults.disabled
    }

    /// Fingerprint of every event popped so far. Equal runs have equal digests.
    pub fn digest(&self) -> u64 {
        self.digest
    }

    /// Blocks both directions between `a` and `b`.
    pub fn partition(&mut self, a: NodeId, b: NodeId) {
        self.partition_one_way(a, b);
        self.partition_one_way(b, a);
    }

    /// Blocks only packets that travel from `from` to `to`.
    pub fn partition_one_way(&mut self, from: NodeId, to: NodeId) {
        self.blocked_links.insert((from, to));
    }

    /// Restores both directions between `a` and `b`.
    pub fn heal(&mut self, a: NodeId, b: NodeId) {
        self.blocked_links.remove(&(a, b));
        self.blocked_links.remove(&(b, a));
    }

    pub fn is_blocked(&self, from: NodeId, to: NodeId) -> bool {
        self.blocked_links.contains(&(from, to))
    }

    /// Stops `node`. Its timers never fire, and packets that arrive while it is down are lost.
    pub fn crash(&mut self, node: NodeId) {
        let status = &mut self.nodes[node.0];
        status.crashed = true;
        status.incarnation += 1;
    }

    pub fn restart(&mut self, node: NodeId) {
        self.nodes[node.0].crashed = false;
    }

    /// Applies a crash to the disk of `node`, with a torn write if the fault plan asks for one.
    pub fn crash_disk(&mut self, node: NodeId, disk: &mut SimDisk) {
        let mut rng = SimRng::derive(self.seed, STREAM_TORN_WRITE, self.disk_crashes);
        self.disk_crashes += 1;
        let at_ms = self.now_ms();
        let torn = disk
            .plan_torn_write(&mut rng, self.config.torn_write_ppm)
            .filter(|torn| {
                let event = FaultEvent::TornWrite {
                    node,
                    key: torn.key.clone(),
                    at_ms,
                };
                self.faults.inject(event).is_some()
            });
        disk.lose_page_cache(torn);
    }

    pub fn send(&mut self, from: NodeId, to: NodeId, msg: M) {
        let seq = self.next_packet_seq;
        self.next_packet_seq += 1;
        if self.is_crashed(from) || self.is_blocked(from, to) {
            return;
        }

        let mut rng = SimRng::derive(self.seed, STREAM_PACKET, seq);
        let dropped = rng.chance(self.config.drop_ppm);
        let duplicated = rng.chance(self.config.duplicate_ppm);
        let latency_ms = self.draw_latency(&mut rng);
        let duplicate_latency_ms = self.draw_latency(&mut rng);

        if dropped && self.faults.inject(FaultEvent::DropPacket { seq }).is_some() {
            return;
        }
        let min_latency_ms = self.config.min_latency_ms;
        let delayed = latency_ms > min_latency_ms
            && self
                .faults
                .inject(FaultEvent::DelayPacket { seq, latency_ms })
                .is_some();
        let duplicate = (duplicated
            && self
                .faults
                .inject(FaultEvent::DuplicatePacket { seq })
                .is_some())
        .then(|| msg.clone());

        let first_latency_ms = if delayed { latency_ms } else { min_latency_ms };
        self.schedule(first_latency_ms, Scheduled::Packet { from, to, msg });
        if let Some(msg) = duplicate {
            self.schedule(duplicate_latency_ms, Scheduled::Packet { from, to, msg });
        }
    }

    /// Fires `timer` on `node` after `delay_ms`, unless the node crashes first.
    pub fn set_timer(&mut self, node: NodeId, delay_ms: u64, timer: T) {
        let incarnation = self.nodes[node.0].incarnation;
        self.schedule(
            delay_ms,
            Scheduled::Timer {
                node,
                incarnation,
                timer,
            },
        );
    }

    /// Advances to the next event. Returns `None` when no packet, timer, or restart is left.
    pub fn next_event(&mut self) -> Option<SimEvent<M, T>> {
        while self.queued_work > 0 {
            let ((at_ms, seq_id), scheduled) = self.queue.pop_first()?;
            self.queued_work -= usize::from(scheduled.is_work());
            self.clock.advance_to(at_ms);
            self.digest = fold_digest(fold_digest(self.digest, at_ms), seq_id);
            match scheduled {
                Scheduled::Packet { from, to, msg } => {
                    if !self.is_crashed(to) && !self.is_blocked(from, to) {
                        return Some(SimEvent::Deliver { from, to, msg });
                    }
                }
                Scheduled::Timer {
                    node,
                    incarnation,
                    timer,
                } => {
                    if self.nodes[node.0].incarnation == incarnation {
                        return Some(SimEvent::Timer { node, timer });
                    }
                }
                Scheduled::Heal { a, b, fault } => {
                    self.heal(a, b);
                    self.faults
                        .record_recovery(fault, FaultEvent::Heal { a, b, at_ms });
                }
                Scheduled::Restart { node, fault } => {
                    self.restart(node);
                    self.faults
                        .record_recovery(fault, FaultEvent::RestartNode { node, at_ms });
                    return Some(SimEvent::Restarted { node });
                }
                Scheduled::NemesisTick => {
                    self.schedule(NEMESIS_INTERVAL_MS, Scheduled::NemesisTick);
                    if let Some(node) = self.run_nemesis() {
                        return Some(SimEvent::Crashed { node });
                    }
                }
            }
        }
        None
    }

    /// Rolls partitions and crashes for one tick. Returns the node that crashed, if any.
    fn run_nemesis(&mut self) -> Option<NodeId> {
        let mut rng = SimRng::derive(self.seed, STREAM_NEMESIS, self.nemesis_ticks);
        self.nemesis_ticks += 1;
        let at_ms = self.now_ms();

        let partition = rng.chance(self.config.partition_probability_ppm);
        let isolated = NodeId(rng.index(self.faulty_nodes));
        let single_peer = NodeId(rng.index(self.faulty_nodes));
        let cut_all_links = rng.chance(500_000);
        let partition_ms = rng.between(PARTITION_DURATION_MS);
        let crash = rng.chance(self.config.crash_probability_ppm);
        let victim = NodeId(rng.index(self.faulty_nodes));
        let crash_ms = rng.between(CRASH_DURATION_MS);

        if partition {
            for peer in (0..self.faulty_nodes).map(NodeId) {
                let selected = peer != isolated && (cut_all_links || peer == single_peer);
                if !selected || self.is_blocked(isolated, peer) {
                    continue;
                }
                let (a, b) = (isolated, peer);
                if let Some(fault) = self.faults.inject(FaultEvent::Partition { a, b, at_ms }) {
                    self.partition(a, b);
                    self.schedule(partition_ms, Scheduled::Heal { a, b, fault });
                }
            }
        }

        if !crash || self.is_crashed(victim) {
            return None;
        }
        let fault = self.faults.inject(FaultEvent::CrashNode {
            node: victim,
            at_ms,
        })?;
        self.crash(victim);
        self.schedule(
            crash_ms,
            Scheduled::Restart {
                node: victim,
                fault,
            },
        );
        Some(victim)
    }

    fn draw_latency(&self, rng: &mut SimRng) -> u64 {
        let min = self.config.min_latency_ms;
        rng.between((min, self.config.reorder_max_latency_ms.max(min)))
    }

    fn schedule(&mut self, delay_ms: u64, scheduled: Scheduled<M, T>) {
        let seq_id = self.next_seq_id;
        self.next_seq_id += 1;
        self.queued_work += usize::from(scheduled.is_work());
        self.queue
            .insert((self.now_ms().saturating_add(delay_ms), seq_id), scheduled);
    }
}

// ============================================================================
// Structured concurrency runtime
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TrySendError<T> {
    Full(T),
    Closed(T),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TryRecvError {
    Empty,
    Closed,
}

#[derive(Debug)]
struct ChannelState<T> {
    items: VecDeque<T>,
    closed: bool,
}

/// Bounded FIFO channel. Clones share the same buffer.
#[derive(Debug)]
pub struct SimChannel<T> {
    capacity: usize,
    state: Rc<RefCell<ChannelState<T>>>,
}

impl<T> Clone for SimChannel<T> {
    fn clone(&self) -> Self {
        Self {
            capacity: self.capacity,
            state: Rc::clone(&self.state),
        }
    }
}

impl<T> SimChannel<T> {
    /// # Panics
    /// Panics when `capacity` is 0, because no `try_send` could ever succeed.
    pub fn new(capacity: usize) -> Self {
        assert!(capacity > 0, "SimChannel capacity must be at least 1");
        Self {
            capacity,
            state: Rc::new(RefCell::new(ChannelState {
                items: VecDeque::with_capacity(capacity),
                closed: false,
            })),
        }
    }

    /// Adds `value`, or gives it back when the channel is full or closed.
    pub fn try_send(&self, value: T) -> Result<(), TrySendError<T>> {
        let mut state = self.state.borrow_mut();
        if state.closed {
            Err(TrySendError::Closed(value))
        } else if state.items.len() == self.capacity {
            Err(TrySendError::Full(value))
        } else {
            state.items.push_back(value);
            Ok(())
        }
    }

    /// Takes the oldest value. A closed channel still delivers the values it holds.
    pub fn try_recv(&self) -> Result<T, TryRecvError> {
        let mut state = self.state.borrow_mut();
        match state.items.pop_front() {
            Some(value) => Ok(value),
            None if state.closed => Err(TryRecvError::Closed),
            None => Err(TryRecvError::Empty),
        }
    }

    pub fn close(&self) {
        self.state.borrow_mut().closed = true;
    }

    pub fn len(&self) -> usize {
        self.state.borrow().items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn capacity(&self) -> usize {
        self.capacity
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TaskId(usize);

/// What a task did in one scheduling step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TaskStep<T> {
    /// The task made progress and can run again.
    Continue,
    /// The task had no effect in this step. It runs again after another task makes progress.
    Blocked,
    Sleep(u64),
    Done(T),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TaskOutcome<T> {
    Completed(T),
    Cancelled,
    /// Every live task was blocked and no sleeper could wake one.
    Deadlocked,
    /// The runtime used its step budget before the task finished.
    StepLimitReached,
}

type TaskBody<'a, T> = Box<dyn FnMut(&mut TaskContext<'a, T>) -> TaskStep<T> + 'a>;

/// Services available to a task during one step.
pub struct TaskContext<'a, T> {
    task: TaskId,
    now_ms: u64,
    rng: SimRng,
    next_task: usize,
    forked: Vec<(TaskId, TaskBody<'a, T>)>,
}

impl<'a, T> TaskContext<'a, T> {
    pub fn task_id(&self) -> TaskId {
        self.task
    }

    pub fn now_ms(&self) -> u64 {
        self.now_ms
    }

    /// Generator private to this task.
    pub fn rng(&mut self) -> &mut SimRng {
        &mut self.rng
    }

    /// Forks a child task. The parent completes only after all its children have ended.
    pub fn fork(
        &mut self,
        body: impl FnMut(&mut TaskContext<'a, T>) -> TaskStep<T> + 'a,
    ) -> TaskId {
        let id = TaskId(self.next_task);
        self.next_task += 1;
        self.forked.push((id, Box::new(body)));
        id
    }
}

enum TaskState<'a, T> {
    Ready(TaskBody<'a, T>),
    Blocked(TaskBody<'a, T>),
    Sleeping(TaskBody<'a, T>, u64),
    /// Finished its own work with this value and waits for its children.
    JoiningChildren(T),
}

struct Task<'a, T> {
    parent: Option<TaskId>,
    rng: SimRng,
    state: TaskState<'a, T>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stall {
    Deadlock,
    StepLimit,
}

impl Stall {
    fn outcome<T>(self) -> TaskOutcome<T> {
        match self {
            Self::Deadlock => TaskOutcome::Deadlocked,
            Self::StepLimit => TaskOutcome::StepLimitReached,
        }
    }
}

/// One scheduling decision: `task` ran at `at_ms`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TaskTraceEntry {
    pub at_ms: u64,
    pub task: TaskId,
}

/// Deterministic cooperative scheduler. The seed selects which ready task runs next.
pub struct SimRuntime<'a, T> {
    seed: u64,
    clock: SimClock,
    rng: SimRng,
    remaining_steps: usize,
    next_task: usize,
    live: BTreeMap<TaskId, Task<'a, T>>,
    outcomes: BTreeMap<TaskId, TaskOutcome<T>>,
    completion_order: Vec<TaskId>,
    trace: Vec<TaskTraceEntry>,
}

impl<'a, T: Clone> SimRuntime<'a, T> {
    /// `max_steps` bounds the total number of task steps, so a livelock ends the run.
    pub fn new(seed: u64, max_steps: usize) -> Self {
        Self {
            seed,
            clock: SimClock::new(),
            rng: SimRng::new(seed),
            remaining_steps: max_steps,
            next_task: 0,
            live: BTreeMap::new(),
            outcomes: BTreeMap::new(),
            completion_order: Vec::new(),
            trace: Vec::new(),
        }
    }

    pub fn now_ms(&self) -> u64 {
        self.clock.now_ms()
    }

    pub fn trace(&self) -> &[TaskTraceEntry] {
        &self.trace
    }

    /// The outcome of a task that has ended.
    pub fn outcome(&self, task: TaskId) -> Option<&TaskOutcome<T>> {
        self.outcomes.get(&task)
    }

    pub fn spawn(
        &mut self,
        body: impl FnMut(&mut TaskContext<'a, T>) -> TaskStep<T> + 'a,
    ) -> TaskId {
        let id = TaskId(self.next_task);
        self.next_task += 1;
        self.insert_task(id, None, Box::new(body));
        id
    }

    /// Runs until every task in `tasks` has ended. Outcomes are in the order of `tasks`.
    pub fn join_all(&mut self, tasks: &[TaskId]) -> Vec<TaskOutcome<T>> {
        while tasks.iter().any(|task| self.live.contains_key(task)) {
            if let Err(stall) = self.step() {
                self.end_all(tasks, &stall.outcome());
            }
        }
        tasks.iter().map(|task| self.ended(*task)).collect()
    }

    /// Runs until the first task in `tasks` completes, then cancels the others and all their
    /// descendants. Returns `Cancelled` when no task in `tasks` can complete any more.
    pub fn race(&mut self, tasks: &[TaskId]) -> TaskOutcome<(TaskId, T)> {
        loop {
            let winner = self
                .completion_order
                .iter()
                .find(|task| tasks.contains(task))
                .copied();
            if let Some(winner) = winner {
                self.end_all(tasks, &TaskOutcome::Cancelled);
                return match self.ended(winner) {
                    TaskOutcome::Completed(value) => TaskOutcome::Completed((winner, value)),
                    TaskOutcome::Cancelled => TaskOutcome::Cancelled,
                    TaskOutcome::Deadlocked => TaskOutcome::Deadlocked,
                    TaskOutcome::StepLimitReached => TaskOutcome::StepLimitReached,
                };
            }
            if !tasks.iter().any(|task| self.live.contains_key(task)) {
                return TaskOutcome::Cancelled;
            }
            if let Err(stall) = self.step() {
                self.end_all(tasks, &stall.outcome());
                return stall.outcome();
            }
        }
    }

    /// Cancels `task` and all its descendants. A task that has ended keeps its outcome.
    pub fn cancel(&mut self, task: TaskId) {
        self.end_subtree(task, &TaskOutcome::Cancelled);
    }

    fn ended(&self, task: TaskId) -> TaskOutcome<T> {
        self.outcomes
            .get(&task)
            .cloned()
            .expect("task id belongs to this runtime")
    }

    fn insert_task(&mut self, id: TaskId, parent: Option<TaskId>, body: TaskBody<'a, T>) {
        self.live.insert(
            id,
            Task {
                parent,
                rng: SimRng::derive(self.seed, STREAM_TASK, id.0 as u64),
                state: TaskState::Ready(body),
            },
        );
    }

    fn step(&mut self) -> Result<(), Stall> {
        if self.remaining_steps == 0 {
            return Err(Stall::StepLimit);
        }
        let id = self.pick_runnable_task().ok_or(Stall::Deadlock)?;
        let Some(Task {
            parent,
            rng,
            state:
                TaskState::Ready(mut body)
                | TaskState::Blocked(mut body)
                | TaskState::Sleeping(mut body, _),
        }) = self.live.remove(&id)
        else {
            unreachable!("only a task with a body is runnable");
        };
        self.remaining_steps -= 1;
        self.trace.push(TaskTraceEntry {
            at_ms: self.now_ms(),
            task: id,
        });

        let mut context = TaskContext {
            task: id,
            now_ms: self.now_ms(),
            rng,
            next_task: self.next_task,
            forked: Vec::new(),
        };
        let step = body(&mut context);
        let TaskContext {
            rng,
            next_task,
            forked,
            ..
        } = context;

        self.next_task = next_task;
        if !matches!(step, TaskStep::Blocked) || !forked.is_empty() {
            self.unblock_all();
        }
        for (child, body) in forked {
            self.insert_task(child, Some(id), body);
        }
        let state = match step {
            TaskStep::Continue => TaskState::Ready(body),
            TaskStep::Blocked => TaskState::Blocked(body),
            TaskStep::Sleep(delay_ms) => {
                TaskState::Sleeping(body, self.now_ms().saturating_add(delay_ms))
            }
            TaskStep::Done(value) => TaskState::JoiningChildren(value),
        };
        self.live.insert(id, Task { parent, rng, state });
        self.complete_if_joined(id);
        Ok(())
    }

    /// Picks a ready task. When none is ready, moves the clock to the next wake time.
    fn pick_runnable_task(&mut self) -> Option<TaskId> {
        let next_wake = self
            .live
            .values()
            .filter_map(|task| match task.state {
                TaskState::Sleeping(_, wake_ms) => Some(wake_ms),
                _ => None,
            })
            .min();
        let any_ready = self
            .live
            .values()
            .any(|task| matches!(task.state, TaskState::Ready(_)));
        if !any_ready {
            self.clock.advance_to(next_wake?);
        }
        let now_ms = self.now_ms();
        let runnable: Vec<TaskId> = self
            .live
            .iter()
            .filter(|(_, task)| match task.state {
                TaskState::Ready(_) => true,
                TaskState::Sleeping(_, wake_ms) => wake_ms <= now_ms,
                TaskState::Blocked(_) | TaskState::JoiningChildren(_) => false,
            })
            .map(|(id, _)| *id)
            .collect();
        Some(runnable[self.rng.index(runnable.len())])
    }

    fn unblock_all(&mut self) {
        self.live = std::mem::take(&mut self.live)
            .into_iter()
            .map(|(id, task)| {
                let state = match task.state {
                    TaskState::Blocked(body) => TaskState::Ready(body),
                    other => other,
                };
                (id, Task { state, ..task })
            })
            .collect();
    }

    fn children_of(&self, parent: TaskId) -> Vec<TaskId> {
        self.live
            .iter()
            .filter(|(_, task)| task.parent == Some(parent))
            .map(|(id, _)| *id)
            .collect()
    }

    /// Publishes the value of `id` when its children have ended, then does the same for ancestors.
    fn complete_if_joined(&mut self, id: TaskId) {
        let mut candidate = Some(id);
        while let Some(id) = candidate {
            let joining = self
                .live
                .get(&id)
                .is_some_and(|task| matches!(task.state, TaskState::JoiningChildren(_)));
            if !joining || !self.children_of(id).is_empty() {
                return;
            }
            let Some(Task {
                parent,
                state: TaskState::JoiningChildren(value),
                ..
            }) = self.live.remove(&id)
            else {
                return;
            };
            self.outcomes.insert(id, TaskOutcome::Completed(value));
            self.completion_order.push(id);
            candidate = parent;
        }
    }

    fn end_all(&mut self, tasks: &[TaskId], outcome: &TaskOutcome<T>) {
        for task in tasks {
            self.end_subtree(*task, outcome);
        }
    }

    fn end_subtree(&mut self, root: TaskId, outcome: &TaskOutcome<T>) {
        let Some(root_task) = self.live.remove(&root) else {
            return;
        };
        self.outcomes.insert(root, outcome.clone());
        let mut descendants = self.children_of(root);
        while let Some(task) = descendants.pop() {
            descendants.extend(self.children_of(task));
            self.live.remove(&task);
            self.outcomes.insert(task, outcome.clone());
        }
        self.unblock_all();
        if let Some(parent) = root_task.parent {
            self.complete_if_joined(parent);
        }
    }
}

// ============================================================================
// Linearizability oracle
// ============================================================================

/// Records client operations as a concurrent history.
///
/// The checker treats operations that share a millisecond as concurrent. A client that needs its
/// own program order must wait at least 1 ms between operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimHistoryRecorder<Op, Resp> {
    calls: Vec<OpCall<Op, Resp>>,
}

impl<Op, Resp> Default for SimHistoryRecorder<Op, Resp> {
    fn default() -> Self {
        Self { calls: Vec::new() }
    }
}

fn history_time(ms: u64) -> usize {
    usize::try_from(ms).expect("virtual time fits in usize")
}

impl<Op: Clone + Eq + Debug, Resp: Clone + Eq + Debug> SimHistoryRecorder<Op, Resp> {
    pub fn new() -> Self {
        Self::default()
    }

    /// Records the start of an operation and returns its id.
    pub fn invoke(&mut self, thread: usize, op: Op, now_ms: u64) -> usize {
        let op_id = self.calls.len();
        self.calls
            .push(OpCall::pending(op_id, thread, op, history_time(now_ms)));
        op_id
    }

    /// Records the response of an operation. Returns false when it already has a response or was
    /// never invoked, so duplicated replies cannot change the history.
    pub fn complete(&mut self, op_id: usize, resp: Resp, now_ms: u64) -> bool {
        match self.calls.get_mut(op_id) {
            Some(call) if !call.is_completed() => {
                call.return_time = Some(history_time(now_ms));
                call.resp = Some(resp);
                true
            }
            _ => false,
        }
    }

    pub fn history(&self) -> &[OpCall<Op, Resp>] {
        &self.calls
    }

    pub fn into_history(self) -> Vec<OpCall<Op, Resp>> {
        self.calls
    }

    pub fn check<S: SequentialSpec<Op = Op, Resp = Resp>>(
        &self,
        spec: &S,
        max_states: usize,
    ) -> LinearizabilityVerdict<Op, Resp> {
        check_linearizable(spec, &self.calls, max_states)
    }
}

const COUNTEREXAMPLE_STATE_LIMIT: usize = 20_000;

fn is_non_linearizable<S: SequentialSpec>(spec: &S, history: &[OpCall<S::Op, S::Resp>]) -> bool {
    matches!(
        check_linearizable(spec, history, COUNTEREXAMPLE_STATE_LIMIT),
        LinearizabilityVerdict::NonLinearizable { .. }
    )
}

/// Whether some order of the operations explains every response when real time is ignored.
fn responses_are_explainable<S: SequentialSpec>(
    spec: &S,
    history: &[OpCall<S::Op, S::Resp>],
) -> bool {
    let untimed: Vec<_> = history
        .iter()
        .cloned()
        .map(|call| OpCall {
            invoke_time: 0,
            return_time: call.return_time.map(|_| 0),
            ..call
        })
        .collect();
    matches!(
        check_linearizable(spec, &untimed, COUNTEREXAMPLE_STATE_LIMIT),
        LinearizabilityVerdict::Linearizable { .. }
    )
}

/// Shrinks a non-linearizable history but keeps the operations that explain each response.
///
/// Plain shrinking can delete the write that a stale read observed and leave a lone read of a value
/// that nobody wrote. This keeps such writes, so the result shows the real-time order violation.
/// Returns `None` when the full history has a response that no order explains.
fn explainable_counterexample<S: SequentialSpec>(
    spec: &S,
    history: &[OpCall<S::Op, S::Resp>],
) -> Option<Vec<OpCall<S::Op, S::Resp>>> {
    if !responses_are_explainable(spec, history) {
        return None;
    }
    let mut best = history.to_vec();
    let mut index = 0;
    while index < best.len() {
        let mut candidate = best.clone();
        candidate.remove(index);
        if is_non_linearizable(spec, &candidate) && responses_are_explainable(spec, &candidate) {
            best = candidate;
            index = 0;
        } else {
            index += 1;
        }
    }
    Some(best)
}

// ============================================================================
// Trial runner and fault schedule shrinker
// ============================================================================

/// Inputs of one deterministic run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimSchedule {
    pub seed: u64,
    pub max_steps: usize,
    pub faults: FaultConfig,
    pub selection: FaultSelection,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvariantViolation {
    pub name: &'static str,
    pub detail: String,
}

/// Observable result of one run. Two runs of the same schedule must be equal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimRun<Op, Resp> {
    pub history: Vec<OpCall<Op, Resp>>,
    pub faults: Vec<InjectedFault>,
    /// Requested faults that the selection suppressed. `FaultSelection::AllExcept` with this mask
    /// gives the same run, whatever selection produced it.
    pub disabled_faults: FaultMask,
    pub invariant_violation: Option<InvariantViolation>,
    pub steps: usize,
    pub digest: u64,
}

/// A system that can run under the deterministic simulator.
///
/// `run` must depend only on `self` and `schedule`, and must stop after `schedule.max_steps` events.
pub trait Simulation {
    type Spec: SequentialSpec;

    fn spec(&self) -> Self::Spec;

    fn run(&self, schedule: &SimSchedule) -> RunOf<Self>;
}

type OpOf<S> = <<S as Simulation>::Spec as SequentialSpec>::Op;
type RespOf<S> = <<S as Simulation>::Spec as SequentialSpec>::Resp;
/// The run type of simulation `S`.
pub type RunOf<S> = SimRun<OpOf<S>, RespOf<S>>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimVerifyConfig {
    pub seed: u64,
    pub trials: usize,
    pub max_steps: usize,
    pub faults: FaultConfig,
    pub max_linearize_states: usize,
    /// Maximum number of runs the shrinker may spend on one failure.
    pub max_shrink_runs: usize,
}

impl Default for SimVerifyConfig {
    fn default() -> Self {
        Self {
            seed: 1,
            trials: 100,
            max_steps: 5_000,
            faults: FaultConfig::default(),
            max_linearize_states: 200_000,
            max_shrink_runs: 2_000,
        }
    }
}

impl SimVerifyConfig {
    fn schedule(&self, seed: u64, max_steps: usize, selection: FaultSelection) -> SimSchedule {
        SimSchedule {
            seed,
            max_steps,
            faults: self.faults,
            selection,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimFailureKind<Op, Resp> {
    NonLinearizable {
        /// Small history that shows the violation.
        counterexample: Vec<OpCall<Op, Resp>>,
    },
    InvariantViolated(InvariantViolation),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimOutcome<Op, Resp> {
    Passed,
    Failed(SimFailureKind<Op, Resp>),
    /// The checker reached its state limit, so the run is neither proved nor refuted.
    Inconclusive {
        reason: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimTrialFailure<Op, Resp> {
    pub trial: usize,
    pub seed: u64,
    pub kind: SimFailureKind<Op, Resp>,
    pub original_faults: Vec<InjectedFault>,
    pub shrunk_faults: Vec<InjectedFault>,
    /// The run that `replay_token` reproduces.
    pub shrunk_run: SimRun<Op, Resp>,
    pub shrink_runs: usize,
    /// True when no single remaining fault can be disabled without losing the failure. False when
    /// the shrinker used `max_shrink_runs` first.
    pub is_minimal: bool,
    pub replay_token: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimVerifyReport<Op, Resp> {
    pub trials_run: usize,
    /// Trials with a linearizable history and no invariant violation.
    pub trials_passed: usize,
    /// Seeds of trials where the linearizability checker reached its state limit.
    pub inconclusive_seeds: Vec<u64>,
    pub completed_ops: usize,
    pub pending_ops: usize,
    /// Injected fault events by `FaultEvent::kind`, over all trials.
    pub fault_counts: BTreeMap<&'static str, usize>,
    /// The first failure. Verification stops there.
    pub failure: Option<SimTrialFailure<Op, Resp>>,
}

impl<Op, Resp> SimVerifyReport<Op, Resp> {
    /// True when every requested trial ran and passed.
    pub fn all_passed(&self) -> bool {
        self.trials_run > 0 && self.trials_passed == self.trials_run
    }
}

pub type ReportOf<S> = SimVerifyReport<OpOf<S>, RespOf<S>>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FailureClass {
    NonLinearizable,
    Invariant(&'static str),
}

/// Cheap classification for the shrinker, without building a counterexample.
fn classify<S: Simulation>(
    spec: &S::Spec,
    run: &RunOf<S>,
    max_states: usize,
) -> Result<Option<FailureClass>, String> {
    let invariant = run
        .invariant_violation
        .as_ref()
        .map(|violation| FailureClass::Invariant(violation.name));
    match check_linearizable(spec, &run.history, max_states) {
        LinearizabilityVerdict::NonLinearizable { .. } => Ok(Some(FailureClass::NonLinearizable)),
        LinearizabilityVerdict::Linearizable { .. } => Ok(invariant),
        LinearizabilityVerdict::Bounded { reason, .. } => match invariant {
            Some(class) => Ok(Some(class)),
            None => Err(reason),
        },
    }
}

/// Judges one run. A linearizability violation takes precedence over an invariant violation.
fn judge<S: Simulation>(
    spec: &S::Spec,
    run: &RunOf<S>,
    max_states: usize,
) -> SimOutcome<OpOf<S>, RespOf<S>> {
    if let LinearizabilityVerdict::NonLinearizable {
        minimal_history, ..
    } = check_linearizable(spec, &run.history, max_states)
    {
        return SimOutcome::Failed(SimFailureKind::NonLinearizable {
            counterexample: explainable_counterexample(spec, &run.history)
                .unwrap_or(minimal_history),
        });
    }
    if let Some(violation) = &run.invariant_violation {
        return SimOutcome::Failed(SimFailureKind::InvariantViolated(violation.clone()));
    }
    match classify::<S>(spec, run, max_states) {
        Err(reason) => SimOutcome::Inconclusive { reason },
        Ok(_) => SimOutcome::Passed,
    }
}

struct FaultShrinker<'s, S: Simulation> {
    simulation: &'s S,
    spec: S::Spec,
    config: &'s SimVerifyConfig,
    seed: u64,
    class: FailureClass,
    runs: usize,
}

fn fault_indices(faults: &[InjectedFault]) -> Vec<usize> {
    let indices: BTreeSet<usize> = faults.iter().map(|fault| fault.index).collect();
    indices.into_iter().collect()
}

/// Sampling rates `(keep_delays_ppm, keep_others_ppm)`, sparsest first. Most faults are packet
/// delays, and most failures do not need them.
const SAMPLE_RATES: [(u32, u32); 6] = [
    (0, 250_000),
    (0, 500_000),
    (0, 1_000_000),
    (20_000, 500_000),
    (50_000, 1_000_000),
    (250_000, 1_000_000),
];
const SAMPLES_PER_RATE: u64 = 40;

impl<S: Simulation> FaultShrinker<'_, S> {
    /// Runs a candidate. Returns the run when it fails in the same way as the original.
    fn failing_run(&mut self, selection: FaultSelection, max_steps: usize) -> Option<RunOf<S>> {
        self.runs += 1;
        let schedule = self.config.schedule(self.seed, max_steps, selection);
        let run = self.simulation.run(&schedule);
        let class = classify::<S>(&self.spec, &run, self.config.max_linearize_states);
        (class == Ok(Some(self.class))).then_some(run)
    }

    fn has_budget(&self) -> bool {
        self.runs < self.config.max_shrink_runs
    }

    /// Returns the smallest failing run found, and whether it is minimal.
    fn shrink(&mut self, original: RunOf<S>) -> (RunOf<S>, bool) {
        let sparse = self.sample_sparse_failure(original);
        let (minimal, is_minimal) = self.remove_faults(sparse);
        (self.truncate_steps(minimal), is_minimal)
    }

    /// Looks for a failing schedule with few faults anywhere in the seed's fault space.
    ///
    /// Disabling one fault changes the timing of everything after it. Removal alone therefore stops
    /// at large schedules in which every fault only preserves the timing of the next one.
    fn sample_sparse_failure(&mut self, original: RunOf<S>) -> RunOf<S> {
        let mut best = original;
        for (rate_index, (keep_delays_ppm, keep_others_ppm)) in (0..).zip(SAMPLE_RATES) {
            let mut improved = false;
            for sample in 0..SAMPLES_PER_RATE {
                if !self.has_budget() {
                    return best;
                }
                let selection = FaultSelection::Sample {
                    sample_seed: rate_index * SAMPLES_PER_RATE + sample,
                    keep_delays_ppm,
                    keep_others_ppm,
                };
                if let Some(run) = self.failing_run(selection, self.config.max_steps)
                    && fault_indices(&run.faults).len() < fault_indices(&best.faults).len()
                {
                    best = run;
                    improved = true;
                }
            }
            if improved {
                break;
            }
        }
        best
    }

    /// Delta debugging: removes chunks of faults, then single faults until none can go.
    fn remove_faults(&mut self, run: RunOf<S>) -> (RunOf<S>, bool) {
        let mut best = run;
        let mut kept = fault_indices(&best.faults);
        let mut chunk = kept.len();
        while !kept.is_empty() {
            let mut removed_any = false;
            let mut start = 0;
            while start < kept.len() {
                if !self.has_budget() {
                    return (best, false);
                }
                let end = (start + chunk).min(kept.len());
                let candidate = kept[..start].iter().chain(&kept[end..]).copied().collect();
                match self.failing_run(FaultSelection::Only(candidate), self.config.max_steps) {
                    Some(run) => {
                        kept = fault_indices(&run.faults);
                        best = run;
                        removed_any = true;
                    }
                    None => start = end,
                }
            }
            if chunk == 1 && !removed_any {
                break;
            }
            chunk = (chunk / 2).max(1);
        }
        (best, true)
    }

    /// Finds a short failing prefix, so the replay stops soon after the violation.
    fn truncate_steps(&mut self, run: RunOf<S>) -> RunOf<S> {
        let selection = FaultSelection::AllExcept(run.disabled_faults.clone());
        let mut passing_steps = 0;
        let mut shortest = run;
        while passing_steps + 1 < shortest.steps {
            let middle = passing_steps + (shortest.steps - passing_steps) / 2;
            match self.failing_run(selection.clone(), middle) {
                Some(shorter) => shortest = shorter,
                None => passing_steps = middle,
            }
        }
        shortest
    }
}

/// Runs `config.trials` seeds. Checks invariants and exact linearizability on each one, and shrinks
/// the first failure to a minimal fault schedule.
pub fn verify_simulation<S: Simulation>(simulation: &S, config: &SimVerifyConfig) -> ReportOf<S> {
    let spec = simulation.spec();
    let mut report = SimVerifyReport {
        trials_run: 0,
        trials_passed: 0,
        inconclusive_seeds: Vec::new(),
        completed_ops: 0,
        pending_ops: 0,
        fault_counts: BTreeMap::new(),
        failure: None,
    };

    for trial in 0..config.trials {
        let seed = SimRng::derive(config.seed, STREAM_TRIAL, trial as u64).next_u64();
        let run = simulation.run(&config.schedule(seed, config.max_steps, FaultSelection::all()));
        report.trials_run += 1;
        let completed = run
            .history
            .iter()
            .filter(|call| call.is_completed())
            .count();
        report.completed_ops += completed;
        report.pending_ops += run.history.len() - completed;
        for fault in &run.faults {
            *report.fault_counts.entry(fault.event.kind()).or_default() += 1;
        }

        match classify::<S>(&spec, &run, config.max_linearize_states) {
            Ok(None) => report.trials_passed += 1,
            Err(_) => report.inconclusive_seeds.push(seed),
            Ok(Some(class)) => {
                report.failure = Some(shrink_failure(simulation, config, trial, seed, class, run));
                break;
            }
        }
    }
    report
}

fn shrink_failure<S: Simulation>(
    simulation: &S,
    config: &SimVerifyConfig,
    trial: usize,
    seed: u64,
    class: FailureClass,
    original: RunOf<S>,
) -> SimTrialFailure<OpOf<S>, RespOf<S>> {
    let original_faults = original.faults.clone();
    let mut shrinker = FaultShrinker {
        simulation,
        spec: simulation.spec(),
        config,
        seed,
        class,
        runs: 0,
    };
    let (run, is_minimal) = shrinker.shrink(original);
    let SimOutcome::Failed(kind) = judge::<S>(&shrinker.spec, &run, config.max_linearize_states)
    else {
        unreachable!("the shrinker keeps only failing runs");
    };
    let token = SimReplayToken {
        seed,
        steps: run.steps,
        disabled: run.disabled_faults.clone(),
    };
    SimTrialFailure {
        trial,
        seed,
        kind,
        original_faults,
        shrunk_faults: run.faults.clone(),
        shrink_runs: shrinker.runs,
        is_minimal,
        replay_token: token.encode(),
        shrunk_run: run,
    }
}

/// A replayed run with its verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimReplay<Op, Resp> {
    pub run: SimRun<Op, Resp>,
    pub outcome: SimOutcome<Op, Resp>,
}

/// Reproduces the run that `token` identifies. `simulation` and `config.faults` must be the ones
/// that produced the token.
pub fn replay_simulation<S: Simulation>(
    simulation: &S,
    config: &SimVerifyConfig,
    token: &str,
) -> Result<SimReplay<OpOf<S>, RespOf<S>>, String> {
    let SimReplayToken {
        seed,
        steps,
        disabled,
    } = SimReplayToken::decode(token)?;
    let run = simulation.run(&config.schedule(seed, steps, FaultSelection::AllExcept(disabled)));
    let outcome = judge::<S>(&simulation.spec(), &run, config.max_linearize_states);
    Ok(SimReplay { run, outcome })
}

// ============================================================================
// Case study: 3-node replicated key-value cluster
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KvOp {
    Put { key: String, value: i64 },
    Get { key: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KvResp {
    Ack,
    Value(Option<i64>),
}

/// Sequential key-value map that starts empty.
#[derive(Debug, Clone, Copy, Default)]
pub struct KvSpec;

impl SequentialSpec for KvSpec {
    type State = BTreeMap<String, i64>;
    type Op = KvOp;
    type Resp = KvResp;

    fn init(&self) -> Self::State {
        BTreeMap::new()
    }

    fn apply(&self, state: &Self::State, op: &Self::Op) -> Option<(Self::Resp, Self::State)> {
        match op {
            KvOp::Put { key, value } => {
                let mut next = state.clone();
                next.insert(key.clone(), *value);
                Some((KvResp::Ack, next))
            }
            KvOp::Get { key } => Some((KvResp::Value(state.get(key).copied()), state.clone())),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KvBugMode {
    /// Correct protocol.
    None,
    /// Nodes acknowledge log entries that are only in the page cache.
    SkipFsync,
    /// A leader answers reads without asking a quorum whether it still leads.
    StaleLeaderRead,
}

/// Replicated key-value store in the style of Raft: elections by epoch, a write-ahead log with
/// checksums, quorum commit after `fsync`, and quorum-fenced reads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KvClusterSim {
    pub bug: KvBugMode,
    pub clients: usize,
    pub ops_per_client: usize,
    /// Also checks that all replicas commit the same entry at each log position. The bug demos turn
    /// this off, because it can catch `SkipFsync` before a client sees the lost write.
    pub check_replica_agreement: bool,
}

impl KvClusterSim {
    pub fn new(bug: KvBugMode) -> Self {
        Self {
            bug,
            clients: 3,
            ops_per_client: 8,
            check_replica_agreement: bug == KvBugMode::None,
        }
    }
}

impl Simulation for KvClusterSim {
    type Spec = KvSpec;

    fn spec(&self) -> KvSpec {
        KvSpec
    }

    fn run(&self, schedule: &SimSchedule) -> SimRun<KvOp, KvResp> {
        let mut world = KvWorld::new(self, schedule);
        let mut steps = 0;
        while steps < schedule.max_steps && !world.is_finished() {
            let Some(event) = world.net.next_event() else {
                break;
            };
            steps += 1;
            world.handle(event);
        }
        SimRun {
            history: world.recorder.into_history(),
            faults: world.net.injected_faults().to_vec(),
            disabled_faults: world.net.disabled_faults().clone(),
            invariant_violation: world.violation,
            steps,
            digest: world.net.digest(),
        }
    }
}

const SERVERS: usize = 3;
const QUORUM: usize = SERVERS / 2 + 1;
const KEYS: [&str; 2] = ["x", "y"];
const FSYNC_MS: u64 = 2;
const HEARTBEAT_MS: u64 = 15;
const ELECTION_TIMEOUT_MS: (u64, u64) = (60, 120);
const CLIENT_THINK_MS: (u64, u64) = (1, 20);
const CLIENT_TIMEOUT_MS: u64 = 40;
const CLIENT_REDIRECT_MS: u64 = 5;
const CLIENT_GIVE_UP_MS: u64 = 400;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Command {
    /// Opens an epoch, so its leader can learn which older entries are committed.
    OpenEpoch,
    Put {
        op_id: usize,
        key: String,
        value: i64,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct LogEntry {
    epoch: u64,
    command: Command,
}

fn checksum(body: &str) -> u64 {
    body.bytes()
        .fold(body.len() as u64, |sum, byte| fold_digest(sum, byte.into()))
}

fn seal_record(body: &str) -> Vec<u8> {
    format!("{body}|{:016x}", checksum(body)).into_bytes()
}

/// Returns the record body, or `None` when a torn write damaged the record.
fn open_record(bytes: &[u8]) -> Option<&str> {
    let (body, sum) = std::str::from_utf8(bytes).ok()?.rsplit_once('|')?;
    (sum == format!("{:016x}", checksum(body))).then_some(body)
}

impl LogEntry {
    fn to_record(&self) -> Vec<u8> {
        let epoch = self.epoch;
        seal_record(&match &self.command {
            Command::OpenEpoch => format!("{epoch}|open"),
            Command::Put { op_id, key, value } => format!("{epoch}|put|{op_id}|{value}|{key}"),
        })
    }

    fn from_record(bytes: &[u8]) -> Option<Self> {
        let mut fields = open_record(bytes)?.splitn(5, '|');
        let epoch = fields.next()?.parse().ok()?;
        let command = match fields.next()? {
            "open" => Command::OpenEpoch,
            "put" => Command::Put {
                op_id: fields.next()?.parse().ok()?,
                value: fields.next()?.parse().ok()?,
                key: fields.next()?.to_string(),
            },
            _ => return None,
        };
        Some(Self { epoch, command })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AppendResult {
    /// The follower holds the leader's log up to `index`.
    Matched { index: usize },
    /// The logs differ. The leader should retry from at most `retry_from`.
    Diverged { retry_from: usize },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum KvMsg {
    Request {
        op_id: usize,
        op: KvOp,
    },
    Reply {
        op_id: usize,
        resp: KvResp,
    },
    NotLeader {
        op_id: usize,
        leader: Option<NodeId>,
    },
    RequestVote {
        epoch: u64,
        last_index: usize,
        last_epoch: u64,
    },
    Vote {
        epoch: u64,
        granted: bool,
    },
    Append {
        epoch: u64,
        prev_index: usize,
        prev_epoch: u64,
        entries: Vec<LogEntry>,
        commit: usize,
        fence: u64,
    },
    AppendReply {
        epoch: u64,
        fence: u64,
        result: AppendResult,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum KvTimer {
    Election,
    Heartbeat {
        epoch: u64,
    },
    /// The leader's own log is on disk up to `index`.
    LeaderFsync {
        epoch: u64,
        index: usize,
    },
    FollowerFsync {
        epoch: u64,
        leader: NodeId,
        index: usize,
        fence: u64,
    },
    NextOp,
    ReplyTimeout {
        op_id: usize,
        attempt: usize,
    },
    Resend {
        op_id: usize,
        attempt: usize,
    },
}

#[derive(Debug, Clone)]
struct FencedRead {
    op_id: usize,
    client: NodeId,
    key: String,
    fence: u64,
}

#[derive(Debug, Clone)]
struct Leadership {
    /// Log position of this epoch's `OpenEpoch` entry.
    opened_at: usize,
    next: [usize; SERVERS],
    /// Highest log position each server acknowledged. The leader's own slot is its local fsync.
    matched: [usize; SERVERS],
    fence: u64,
    acked_fence: [u64; SERVERS],
    reads: Vec<FencedRead>,
    waiting_puts: BTreeMap<usize, NodeId>,
}

#[derive(Debug, Clone)]
enum Role {
    Follower,
    Candidate { votes: BTreeSet<NodeId> },
    Leader(Leadership),
}

#[derive(Debug, Clone)]
struct KvServer {
    disk: SimDisk,
    epoch: u64,
    voted_for: Option<NodeId>,
    /// Log positions are 1-based. Position 0 means "before the first entry".
    log: Vec<LogEntry>,
    commit: usize,
    role: Role,
    known_leader: Option<NodeId>,
    election_deadline_ms: u64,
    rng: SimRng,
}

const VOTE_KEY: &str = "vote";
const WAL_PREFIX: &str = "wal/";

fn wal_key(index: usize) -> String {
    format!("{WAL_PREFIX}{index:08}")
}

impl KvServer {
    fn new(rng: SimRng) -> Self {
        Self {
            disk: SimDisk::new(),
            epoch: 0,
            voted_for: None,
            log: Vec::new(),
            commit: 0,
            role: Role::Follower,
            known_leader: None,
            election_deadline_ms: 0,
            rng,
        }
    }

    /// Rebuilds the server from its disk after a crash.
    fn recover(disk: SimDisk, rng: SimRng) -> Self {
        let mut server = Self::new(rng);
        server.disk = disk;
        if let Some((epoch, voted_for)) = server.disk.read(VOTE_KEY).and_then(Self::parse_vote) {
            server.epoch = epoch;
            server.voted_for = voted_for;
        }
        while let Some(entry) = server
            .disk
            .read(&wal_key(server.log.len() + 1))
            .and_then(LogEntry::from_record)
        {
            server.log.push(entry);
        }
        // Records after a torn one must go. A later append at the torn position would otherwise
        // join them to an entry they never followed.
        let first_invalid = wal_key(server.log.len() + 1);
        for key in server.disk.keys() {
            if key.starts_with(WAL_PREFIX) && key >= first_invalid {
                server.disk.delete(key);
            }
        }
        server.disk.fsync();
        server
    }

    fn parse_vote(bytes: &[u8]) -> Option<(u64, Option<NodeId>)> {
        let (epoch, vote) = open_record(bytes)?.split_once('|')?;
        let voted_for = match vote {
            "none" => None,
            node => Some(NodeId(node.parse().ok()?)),
        };
        Some((epoch.parse().ok()?, voted_for))
    }

    /// Makes the epoch and vote durable before any message can reveal them.
    fn persist_vote(&mut self) {
        let vote = self
            .voted_for
            .map_or_else(|| "none".to_string(), |node| node.0.to_string());
        self.disk
            .write(VOTE_KEY, seal_record(&format!("{}|{vote}", self.epoch)));
        self.disk.fsync();
    }

    fn epoch_at(&self, index: usize) -> Option<u64> {
        match index {
            0 => Some(0),
            _ => self.log.get(index - 1).map(|entry| entry.epoch),
        }
    }

    fn last_position(&self) -> (u64, usize) {
        let index = self.log.len();
        (self.log.last().map_or(0, |entry| entry.epoch), index)
    }

    fn append(&mut self, entry: LogEntry) {
        self.disk
            .write(wal_key(self.log.len() + 1), entry.to_record());
        self.log.push(entry);
    }

    fn truncate(&mut self, len: usize) {
        for index in len + 1..=self.log.len() {
            self.disk.delete(wal_key(index));
        }
        self.log.truncate(len);
        self.commit = self.commit.min(len);
    }

    /// Merges entries that follow `prev_index`. Entries already present stay untouched on disk.
    fn merge(&mut self, prev_index: usize, entries: Vec<LogEntry>) {
        for (index, entry) in (prev_index + 1..).zip(entries) {
            if self.epoch_at(index) == Some(entry.epoch) {
                continue;
            }
            self.truncate(index - 1);
            self.append(entry);
        }
    }

    fn position_of_put(&self, wanted: usize) -> Option<usize> {
        self.log
            .iter()
            .position(
                |entry| matches!(&entry.command, Command::Put { op_id, .. } if *op_id == wanted),
            )
            .map(|offset| offset + 1)
    }

    fn committed_value(&self, wanted: &str) -> Option<i64> {
        self.log[..self.commit]
            .iter()
            .rev()
            .find_map(|entry| match &entry.command {
                Command::Put { key, value, .. } if key == wanted => Some(*value),
                Command::Put { .. } | Command::OpenEpoch => None,
            })
    }
}

#[derive(Debug, Clone)]
struct ActiveOp {
    op_id: usize,
    op: KvOp,
    attempt: usize,
    started_ms: u64,
}

#[derive(Debug, Clone)]
struct KvClient {
    target: NodeId,
    remaining_ops: usize,
    active: Option<ActiveOp>,
    rng: SimRng,
}

struct KvWorld {
    bug: KvBugMode,
    check_replica_agreement: bool,
    net: SimNet<KvMsg, KvTimer>,
    servers: Vec<KvServer>,
    clients: Vec<KvClient>,
    recorder: SimHistoryRecorder<KvOp, KvResp>,
    leader_of_epoch: BTreeMap<u64, NodeId>,
    committed: Vec<LogEntry>,
    violation: Option<InvariantViolation>,
}

fn peers_of(server: NodeId) -> impl Iterator<Item = NodeId> {
    (0..SERVERS).map(NodeId).filter(move |peer| *peer != server)
}

impl KvWorld {
    fn new(sim: &KvClusterSim, schedule: &SimSchedule) -> Self {
        let mut world = Self {
            bug: sim.bug,
            check_replica_agreement: sim.check_replica_agreement,
            net: SimNet::new(
                schedule.seed,
                schedule.faults,
                schedule.selection.clone(),
                SERVERS + sim.clients,
                SERVERS,
            ),
            servers: (0..SERVERS as u64)
                .map(|id| KvServer::new(SimRng::derive(schedule.seed, STREAM_SERVER, id)))
                .collect(),
            clients: (0..sim.clients)
                .map(|id| KvClient {
                    target: NodeId(id % SERVERS),
                    remaining_ops: sim.ops_per_client,
                    active: None,
                    rng: SimRng::derive(schedule.seed, STREAM_CLIENT, id as u64),
                })
                .collect(),
            recorder: SimHistoryRecorder::new(),
            leader_of_epoch: BTreeMap::new(),
            committed: Vec::new(),
            violation: None,
        };
        for server in (0..SERVERS).map(NodeId) {
            world.start_election_timer(server);
        }
        for client in 0..sim.clients {
            world.think(client);
        }
        world
    }

    fn is_finished(&self) -> bool {
        self.clients
            .iter()
            .all(|client| client.remaining_ops == 0 && client.active.is_none())
    }

    fn handle(&mut self, event: SimEvent<KvMsg, KvTimer>) {
        match event {
            SimEvent::Deliver { from, to, msg } => self.on_message(from, to, msg),
            SimEvent::Timer { node, timer } => self.on_timer(node, timer),
            SimEvent::Crashed { node } => {
                self.net.crash_disk(node, &mut self.servers[node.0].disk);
            }
            SimEvent::Restarted { node } => {
                let crashed = &mut self.servers[node.0];
                let disk = std::mem::take(&mut crashed.disk);
                *crashed = KvServer::recover(disk, crashed.rng.clone());
                self.start_election_timer(node);
            }
        }
    }

    fn on_message(&mut self, from: NodeId, to: NodeId, msg: KvMsg) {
        match msg {
            KvMsg::Request { op_id, op } => self.on_request(to, from, op_id, op),
            KvMsg::Reply { op_id, resp } => self.on_reply(to, op_id, resp),
            KvMsg::NotLeader { op_id, leader } => self.on_not_leader(to, op_id, leader),
            KvMsg::RequestVote {
                epoch,
                last_index,
                last_epoch,
            } => self.on_request_vote(to, from, epoch, (last_epoch, last_index)),
            KvMsg::Vote { epoch, granted } => self.on_vote(to, from, epoch, granted),
            KvMsg::Append {
                epoch,
                prev_index,
                prev_epoch,
                entries,
                commit,
                fence,
            } => {
                let result = self.on_append(to, from, epoch, (prev_epoch, prev_index), entries);
                self.answer_append(to, from, commit, fence, result);
            }
            KvMsg::AppendReply {
                epoch,
                fence,
                result,
            } => self.on_append_reply(to, from, epoch, fence, result),
        }
    }

    fn on_timer(&mut self, node: NodeId, timer: KvTimer) {
        match timer {
            KvTimer::Election => self.on_election_timer(node),
            KvTimer::Heartbeat { epoch } => {
                if self.leads(node, epoch) {
                    self.broadcast_append(node);
                    self.net
                        .set_timer(node, HEARTBEAT_MS, KvTimer::Heartbeat { epoch });
                }
            }
            KvTimer::LeaderFsync { epoch, index } => {
                self.servers[node.0].disk.fsync();
                if self.leads(node, epoch) {
                    self.record_match(node, node, index);
                }
            }
            KvTimer::FollowerFsync {
                epoch,
                leader,
                index,
                fence,
            } => {
                let server = &mut self.servers[node.0];
                server.disk.fsync();
                // Within one epoch a follower never drops entries it matched, so `index` holds.
                if server.epoch == epoch {
                    self.send_append_reply(node, leader, fence, AppendResult::Matched { index });
                }
            }
            KvTimer::NextOp => self.start_op(node),
            KvTimer::ReplyTimeout { op_id, attempt } => {
                if self.is_current_attempt(node, op_id, attempt) {
                    let client = self.client_mut(node);
                    client.target = NodeId((client.target.0 + 1) % SERVERS);
                    self.retry_op(node, 0);
                }
            }
            KvTimer::Resend { op_id, attempt } => {
                if self.is_current_attempt(node, op_id, attempt) {
                    self.send_request(node);
                }
            }
        }
    }

    // Elections ---------------------------------------------------------------

    fn reset_election_deadline(&mut self, node: NodeId) -> u64 {
        let server = &mut self.servers[node.0];
        let timeout_ms = server.rng.between(ELECTION_TIMEOUT_MS);
        server.election_deadline_ms = self.net.now_ms() + timeout_ms;
        timeout_ms
    }

    fn start_election_timer(&mut self, node: NodeId) {
        let timeout_ms = self.reset_election_deadline(node);
        self.net.set_timer(node, timeout_ms, KvTimer::Election);
    }

    fn on_election_timer(&mut self, node: NodeId) {
        let now_ms = self.net.now_ms();
        let server = &mut self.servers[node.0];
        if matches!(server.role, Role::Leader(_)) {
            self.start_election_timer(node);
            return;
        }
        if now_ms < server.election_deadline_ms {
            let delay_ms = server.election_deadline_ms - now_ms;
            self.net.set_timer(node, delay_ms, KvTimer::Election);
            return;
        }

        server.epoch += 1;
        server.voted_for = Some(node);
        server.known_leader = None;
        server.role = Role::Candidate {
            votes: BTreeSet::from([node]),
        };
        server.persist_vote();
        let epoch = server.epoch;
        let (last_epoch, last_index) = server.last_position();
        for peer in peers_of(node) {
            self.net.send(
                node,
                peer,
                KvMsg::RequestVote {
                    epoch,
                    last_index,
                    last_epoch,
                },
            );
        }
        self.start_election_timer(node);
    }

    /// Follows a higher epoch, which fences off anything this server did as leader before.
    fn observe_epoch(&mut self, node: NodeId, epoch: u64) {
        let server = &mut self.servers[node.0];
        if epoch > server.epoch {
            server.epoch = epoch;
            server.voted_for = None;
            server.known_leader = None;
            server.role = Role::Follower;
            server.persist_vote();
        }
    }

    fn on_request_vote(
        &mut self,
        node: NodeId,
        candidate: NodeId,
        epoch: u64,
        candidate_position: (u64, usize),
    ) {
        self.observe_epoch(node, epoch);
        let server = &mut self.servers[node.0];
        let granted = epoch == server.epoch
            && server.voted_for.is_none_or(|vote| vote == candidate)
            && candidate_position >= server.last_position();
        let current_epoch = server.epoch;
        if granted {
            server.voted_for = Some(candidate);
            server.persist_vote();
            self.reset_election_deadline(node);
        }
        self.net.send(
            node,
            candidate,
            KvMsg::Vote {
                epoch: current_epoch,
                granted,
            },
        );
    }

    fn on_vote(&mut self, node: NodeId, voter: NodeId, epoch: u64, granted: bool) {
        self.observe_epoch(node, epoch);
        let server = &mut self.servers[node.0];
        if epoch != server.epoch || !granted {
            return;
        }
        let Role::Candidate { votes } = &mut server.role else {
            return;
        };
        votes.insert(voter);
        if votes.len() >= QUORUM {
            self.become_leader(node);
        }
    }

    fn become_leader(&mut self, node: NodeId) {
        let server = &mut self.servers[node.0];
        let epoch = server.epoch;
        let opened_at = server.log.len() + 1;
        server.known_leader = Some(node);
        server.role = Role::Leader(Leadership {
            opened_at,
            next: [opened_at; SERVERS],
            matched: [0; SERVERS],
            fence: 0,
            acked_fence: [0; SERVERS],
            reads: Vec::new(),
            waiting_puts: BTreeMap::new(),
        });

        let previous = self.leader_of_epoch.insert(epoch, node);
        if let Some(previous) = previous.filter(|previous| *previous != node) {
            self.report_violation(
                "one_leader_per_epoch",
                format!("epoch {epoch} elected both {previous:?} and {node:?}"),
            );
        }
        self.replicate(node, Command::OpenEpoch);
        self.net
            .set_timer(node, HEARTBEAT_MS, KvTimer::Heartbeat { epoch });
    }

    // Replication -------------------------------------------------------------

    fn leads(&self, node: NodeId, epoch: u64) -> bool {
        let server = &self.servers[node.0];
        server.epoch == epoch && matches!(server.role, Role::Leader(_))
    }

    fn leadership_mut(&mut self, node: NodeId) -> Option<&mut Leadership> {
        match &mut self.servers[node.0].role {
            Role::Leader(leadership) => Some(leadership),
            Role::Follower | Role::Candidate { .. } => None,
        }
    }

    fn replicate(&mut self, leader: NodeId, command: Command) {
        let server = &mut self.servers[leader.0];
        let epoch = server.epoch;
        server.append(LogEntry { epoch, command });
        let index = server.log.len();
        self.broadcast_append(leader);
        if self.bug == KvBugMode::SkipFsync {
            self.record_match(leader, leader, index);
        } else {
            self.net
                .set_timer(leader, FSYNC_MS, KvTimer::LeaderFsync { epoch, index });
        }
    }

    fn broadcast_append(&mut self, leader: NodeId) {
        for peer in peers_of(leader) {
            let server = &self.servers[leader.0];
            let Role::Leader(leadership) = &server.role else {
                return;
            };
            let prev_index = leadership.next[peer.0] - 1;
            let msg = KvMsg::Append {
                epoch: server.epoch,
                prev_index,
                prev_epoch: server.epoch_at(prev_index).unwrap_or(0),
                entries: server.log[prev_index..].to_vec(),
                commit: server.commit,
                fence: leadership.fence,
            };
            self.net.send(leader, peer, msg);
        }
    }

    /// Merges entries from a leader. Returns `None` when the sender's epoch is over.
    fn on_append(
        &mut self,
        node: NodeId,
        leader: NodeId,
        epoch: u64,
        (prev_epoch, prev_index): (u64, usize),
        entries: Vec<LogEntry>,
    ) -> Option<AppendResult> {
        self.observe_epoch(node, epoch);
        if epoch < self.servers[node.0].epoch {
            return None;
        }
        self.reset_election_deadline(node);
        let server = &mut self.servers[node.0];
        server.role = Role::Follower;
        server.known_leader = Some(leader);
        if server.epoch_at(prev_index) != Some(prev_epoch) {
            return Some(AppendResult::Diverged {
                retry_from: prev_index.min(server.log.len() + 1),
            });
        }
        let index = prev_index + entries.len();
        server.merge(prev_index, entries);
        Some(AppendResult::Matched { index })
    }

    fn answer_append(
        &mut self,
        node: NodeId,
        leader: NodeId,
        leader_commit: usize,
        fence: u64,
        result: Option<AppendResult>,
    ) {
        match result {
            Some(AppendResult::Matched { index }) => {
                self.advance_commit(node, leader_commit.min(index));
                if self.bug == KvBugMode::SkipFsync {
                    self.send_append_reply(node, leader, fence, AppendResult::Matched { index });
                } else {
                    let epoch = self.servers[node.0].epoch;
                    self.net.set_timer(
                        node,
                        FSYNC_MS,
                        KvTimer::FollowerFsync {
                            epoch,
                            leader,
                            index,
                            fence,
                        },
                    );
                }
            }
            Some(diverged) => self.send_append_reply(node, leader, fence, diverged),
            // The reply carries this server's higher epoch, which makes the old leader step down.
            None => self.send_append_reply(
                node,
                leader,
                fence,
                AppendResult::Diverged { retry_from: 1 },
            ),
        }
    }

    fn send_append_reply(
        &mut self,
        node: NodeId,
        leader: NodeId,
        fence: u64,
        result: AppendResult,
    ) {
        let epoch = self.servers[node.0].epoch;
        self.net.send(
            node,
            leader,
            KvMsg::AppendReply {
                epoch,
                fence,
                result,
            },
        );
    }

    fn on_append_reply(
        &mut self,
        node: NodeId,
        follower: NodeId,
        epoch: u64,
        fence: u64,
        result: AppendResult,
    ) {
        self.observe_epoch(node, epoch);
        if !self.leads(node, epoch) {
            return;
        }
        match result {
            AppendResult::Matched { index } => {
                if let Some(leadership) = self.leadership_mut(node) {
                    let acked = &mut leadership.acked_fence[follower.0];
                    *acked = fence.max(*acked);
                }
                self.record_match(node, follower, index);
                self.serve_fenced_reads(node);
            }
            AppendResult::Diverged { retry_from } => {
                if let Some(leadership) = self.leadership_mut(node) {
                    let next = &mut leadership.next[follower.0];
                    *next = retry_from.clamp(leadership.matched[follower.0] + 1, *next);
                }
            }
        }
    }

    /// Notes that `server` holds the leader's log up to `index`, then commits what a quorum holds.
    fn record_match(&mut self, leader: NodeId, server: NodeId, index: usize) {
        let Some(leadership) = self.leadership_mut(leader) else {
            return;
        };
        let matched = &mut leadership.matched[server.0];
        *matched = index.max(*matched);
        leadership.next[server.0] = leadership.next[server.0].max(*matched + 1);

        let mut ordered = leadership.matched;
        ordered.sort_unstable();
        let quorum_index = ordered[SERVERS - QUORUM];
        // Only entries of the current epoch commit by counting. Older ones commit with them.
        let node = &self.servers[leader.0];
        if node.epoch_at(quorum_index) != Some(node.epoch) {
            return;
        }
        self.advance_commit(leader, quorum_index);
        self.acknowledge_committed_puts(leader);
    }

    fn advance_commit(&mut self, node: NodeId, commit: usize) {
        let server = &mut self.servers[node.0];
        let previous = server.commit;
        if commit <= previous {
            return;
        }
        server.commit = commit;
        if !self.check_replica_agreement {
            return;
        }
        for index in previous + 1..=commit {
            let entry = self.servers[node.0].log[index - 1].clone();
            match self.committed.get(index - 1) {
                None => self.committed.push(entry),
                Some(agreed) if *agreed == entry => {}
                Some(agreed) => {
                    let detail = format!(
                        "{node:?} committed {entry:?} at position {index}, but {agreed:?} was \
                         already committed there"
                    );
                    self.report_violation("replica_agreement", detail);
                    return;
                }
            }
        }
    }

    fn acknowledge_committed_puts(&mut self, leader: NodeId) {
        let server = &mut self.servers[leader.0];
        let Role::Leader(leadership) = &mut server.role else {
            return;
        };
        let mut acknowledged = Vec::new();
        for entry in &server.log[..server.commit] {
            if let Command::Put { op_id, .. } = &entry.command
                && let Some(client) = leadership.waiting_puts.remove(op_id)
            {
                acknowledged.push((client, *op_id));
            }
        }
        for (client, op_id) in acknowledged {
            self.reply(leader, client, op_id, KvResp::Ack);
        }
    }

    fn report_violation(&mut self, name: &'static str, detail: String) {
        self.violation
            .get_or_insert(InvariantViolation { name, detail });
    }

    // Client requests on servers ----------------------------------------------

    fn reply(&mut self, server: NodeId, client: NodeId, op_id: usize, resp: KvResp) {
        self.net.send(server, client, KvMsg::Reply { op_id, resp });
    }

    fn on_request(&mut self, node: NodeId, client: NodeId, op_id: usize, op: KvOp) {
        if !matches!(self.servers[node.0].role, Role::Leader(_)) {
            let leader = self.servers[node.0].known_leader;
            self.net
                .send(node, client, KvMsg::NotLeader { op_id, leader });
            return;
        }
        match op {
            KvOp::Put { key, value } => self.on_put(node, client, op_id, key, value),
            KvOp::Get { key } => self.on_get(node, client, op_id, key),
        }
    }

    /// Appends a put once. A retried or duplicated request joins the entry already in the log.
    fn on_put(&mut self, node: NodeId, client: NodeId, op_id: usize, key: String, value: i64) {
        let server = &self.servers[node.0];
        let position = server.position_of_put(op_id);
        if position.is_some_and(|position| position <= server.commit) {
            self.reply(node, client, op_id, KvResp::Ack);
            return;
        }
        if let Some(leadership) = self.leadership_mut(node) {
            leadership.waiting_puts.insert(op_id, client);
        }
        if position.is_none() {
            self.replicate(node, Command::Put { op_id, key, value });
        }
    }

    fn on_get(&mut self, node: NodeId, client: NodeId, op_id: usize, key: String) {
        let commit = self.servers[node.0].commit;
        let serves_unfenced = self.bug == KvBugMode::StaleLeaderRead;
        let Some(leadership) = self.leadership_mut(node) else {
            return;
        };
        // Until this epoch has a committed entry, the leader does not know which older entries are
        // committed. The client retries.
        if commit < leadership.opened_at {
            return;
        }
        if serves_unfenced {
            let value = self.servers[node.0].committed_value(&key);
            self.reply(node, client, op_id, KvResp::Value(value));
            return;
        }
        leadership.fence += 1;
        let fence = leadership.fence;
        leadership.reads.push(FencedRead {
            op_id,
            client,
            key,
            fence,
        });
        self.broadcast_append(node);
    }

    /// Answers reads whose fence a quorum acknowledged after the read arrived. No newer leader can
    /// have committed a write before such a read began.
    fn serve_fenced_reads(&mut self, node: NodeId) {
        let Some(leadership) = self.leadership_mut(node) else {
            return;
        };
        let acked_fence = leadership.acked_fence;
        let (ready, waiting): (Vec<_>, Vec<_>) = std::mem::take(&mut leadership.reads)
            .into_iter()
            .partition(|read| {
                let followers = acked_fence.iter().filter(|acked| **acked >= read.fence);
                1 + followers.count() >= QUORUM
            });
        leadership.reads = waiting;
        for read in ready {
            let value = self.servers[node.0].committed_value(&read.key);
            self.reply(node, read.client, read.op_id, KvResp::Value(value));
        }
    }

    // Clients -----------------------------------------------------------------

    fn client_mut(&mut self, node: NodeId) -> &mut KvClient {
        &mut self.clients[node.0 - SERVERS]
    }

    fn think(&mut self, client: usize) {
        let think_ms = self.clients[client].rng.between(CLIENT_THINK_MS);
        self.net
            .set_timer(NodeId(SERVERS + client), think_ms, KvTimer::NextOp);
    }

    fn start_op(&mut self, node: NodeId) {
        let started_ms = self.net.now_ms();
        let unique_value = self.recorder.history().len() as i64 + 1;
        let client = self.client_mut(node);
        if client.remaining_ops == 0 {
            return;
        }
        client.remaining_ops -= 1;
        let key = KEYS[client.rng.index(KEYS.len())].to_string();
        let op = if client.rng.chance(500_000) {
            KvOp::Put {
                key,
                value: unique_value,
            }
        } else {
            KvOp::Get { key }
        };
        let op_id = self
            .recorder
            .invoke(node.0 - SERVERS, op.clone(), started_ms);
        self.client_mut(node).active = Some(ActiveOp {
            op_id,
            op,
            attempt: 0,
            started_ms,
        });
        self.send_request(node);
    }

    fn is_current_attempt(&mut self, node: NodeId, op_id: usize, attempt: usize) -> bool {
        self.client_mut(node)
            .active
            .as_ref()
            .is_some_and(|active| active.op_id == op_id && active.attempt == attempt)
    }

    fn send_request(&mut self, node: NodeId) {
        let client = self.client_mut(node);
        let target = client.target;
        let Some(ActiveOp {
            op_id, op, attempt, ..
        }) = client.active.clone()
        else {
            return;
        };
        self.net.send(node, target, KvMsg::Request { op_id, op });
        self.net.set_timer(
            node,
            CLIENT_TIMEOUT_MS,
            KvTimer::ReplyTimeout { op_id, attempt },
        );
    }

    /// Schedules another attempt, or leaves the operation pending when the client gives up.
    fn retry_op(&mut self, node: NodeId, delay_ms: u64) {
        let now_ms = self.net.now_ms();
        let client = self.client_mut(node);
        let Some(active) = &mut client.active else {
            return;
        };
        if now_ms >= active.started_ms + CLIENT_GIVE_UP_MS {
            client.active = None;
            self.think(node.0 - SERVERS);
            return;
        }
        active.attempt += 1;
        let (op_id, attempt) = (active.op_id, active.attempt);
        self.net
            .set_timer(node, delay_ms, KvTimer::Resend { op_id, attempt });
    }

    fn on_reply(&mut self, node: NodeId, op_id: usize, resp: KvResp) {
        let now_ms = self.net.now_ms();
        let client = self.client_mut(node);
        if client.active.as_ref().map(|active| active.op_id) != Some(op_id) {
            return;
        }
        client.active = None;
        self.recorder.complete(op_id, resp, now_ms);
        self.think(node.0 - SERVERS);
    }

    fn on_not_leader(&mut self, node: NodeId, op_id: usize, leader: Option<NodeId>) {
        let client = self.client_mut(node);
        if client.active.as_ref().map(|active| active.op_id) != Some(op_id) {
            return;
        }
        client.target = leader.unwrap_or(NodeId((client.target.0 + 1) % SERVERS));
        self.retry_op(node, CLIENT_REDIRECT_MS);
    }
}

// ============================================================================
// Clarity model chaos simulator
// ============================================================================

/// Named fault intensity for `clarity sim --fault-profile`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum FaultProfile {
    Mild,
    #[default]
    Chaos,
    Extreme,
}

impl FaultProfile {
    pub const ALL: [Self; 3] = [Self::Mild, Self::Chaos, Self::Extreme];

    pub fn parse_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|p| p.as_str() == name)
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Mild => "mild",
            Self::Chaos => "chaos",
            Self::Extreme => "extreme",
        }
    }

    pub fn config(self) -> FaultConfig {
        match self {
            Self::Mild => FaultConfig {
                drop_ppm: 5_000,
                duplicate_ppm: 5_000,
                min_latency_ms: 1,
                reorder_max_latency_ms: 5,
                partition_probability_ppm: 5_000,
                crash_probability_ppm: 5_000,
                torn_write_ppm: 100_000,
            },
            Self::Chaos => FaultConfig::default(),
            Self::Extreme => FaultConfig {
                drop_ppm: 60_000,
                duplicate_ppm: 60_000,
                min_latency_ms: 1,
                reorder_max_latency_ms: 18,
                partition_probability_ppm: 45_000,
                crash_probability_ppm: 45_000,
                torn_write_ppm: 900_000,
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelSimConfig {
    pub seed: u64,
    pub trials: usize,
    pub max_steps: usize,
    /// Partition rates do not apply, because a model has no network links.
    pub faults: FaultConfig,
}

impl Default for ModelSimConfig {
    fn default() -> Self {
        Self {
            seed: 1,
            trials: 100,
            max_steps: 200,
            faults: FaultConfig::default(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelViolation {
    pub property: String,
    pub detail: String,
}

pub type ModelTrace = Vec<TraceStep<ModelState, String>>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelSimFailure {
    pub trial: usize,
    pub seed: u64,
    pub violation: ModelViolation,
    /// Actions and crashes that the failing trial ran before the violation.
    pub original_steps: usize,
    /// Shortest action sequence to the same violation. It starts with the initial state.
    pub shrunk_trace: ModelTrace,
    pub replay_token: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelSimReport {
    pub module_name: String,
    pub model_name: String,
    pub span: Span,
    pub trials_run: usize,
    pub trials_passed: usize,
    pub actions_run: usize,
    /// Crash, restart, and recovery cycles. Every recovered state is checked like any other state.
    pub crashes: usize,
    pub distinct_states: usize,
    pub virtual_ms: u64,
    /// The first failure. Simulation of this model stops there.
    pub failure: Option<ModelSimFailure>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModelReplayOutcome {
    Reproduced(ModelViolation),
    /// Every action ran and the final state satisfies all invariants.
    Passed,
    /// `action` is no longer enabled, so the recorded trace cannot happen any more.
    Diverged {
        step: usize,
        action: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelReplay {
    pub module_name: String,
    pub model_name: String,
    pub span: Span,
    pub trace: ModelTrace,
    pub outcome: ModelReplayOutcome,
}

pub fn format_model_trace(trace: &[TraceStep<ModelState, String>]) -> String {
    format_counterexample_trace(&CounterexampleTrace::Finite {
        steps: trace.to_vec(),
    })
}

/// Identifies one action sequence of one model.
///
/// The text form is `clr1_sim_model_<model_hex>_<actions>`. `actions` lists transition indices
/// joined with `-`, where `2x5` means that transition 2 runs five times, or is `init` for an empty
/// sequence. A shrunk trace is not a function of a seed, so the token carries the trace itself.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ModelReplayToken {
    model: u32,
    actions: Vec<usize>,
}

const MODEL_TOKEN_PREFIX: &str = "clr1_sim_model_";
const MODEL_TOKEN_MAX_ACTIONS: usize = 1_000_000;

/// True for tokens that `replay_clarity_model_token` accepts, as opposed to `replay_simulation`.
pub fn is_model_replay_token(token: &str) -> bool {
    token.starts_with(MODEL_TOKEN_PREFIX)
}

impl ModelReplayToken {
    fn encode(&self) -> String {
        let runs: Vec<String> = self
            .actions
            .chunk_by(|a, b| a == b)
            .map(|run| match run.len() {
                1 => run[0].to_string(),
                count => format!("{}x{count}", run[0]),
            })
            .collect();
        let actions = if runs.is_empty() {
            "init".to_string()
        } else {
            runs.join("-")
        };
        format!("{MODEL_TOKEN_PREFIX}{:08x}_{actions}", self.model)
    }

    /// Parses a token. Only the exact text that `encode` produces is accepted.
    fn decode(text: &str) -> Result<Self, String> {
        Self::decode_fields(text)
            .filter(|token| token.encode() == text)
            .ok_or_else(|| format!("invalid model simulation replay token '{text}'"))
    }

    fn decode_fields(text: &str) -> Option<Self> {
        let (model, sequence) = text.strip_prefix(MODEL_TOKEN_PREFIX)?.split_once('_')?;
        let model = u32::from_str_radix(model, 16).ok()?;
        let mut actions = Vec::new();
        if sequence != "init" {
            for run in sequence.split('-') {
                let (action, count) = run.split_once('x').unwrap_or((run, "1"));
                let count: usize = count.parse().ok()?;
                if count > MODEL_TOKEN_MAX_ACTIONS - actions.len() {
                    return None;
                }
                actions.extend(std::iter::repeat_n(action.parse::<usize>().ok()?, count));
            }
        }
        Some(Self { model, actions })
    }
}

/// Identifies a model by its name and transition list. Guards and bodies are left out on purpose,
/// so a token still replays after a fix and can show that the trace no longer fails.
fn model_fingerprint(module: &CheckedModule, model: &CheckedModel) -> u32 {
    let names = [&module.name, &model.name]
        .into_iter()
        .chain(model.transitions.iter().map(|transition| &transition.name));
    let digest = names.fold(0, |digest, name| {
        name.bytes().fold(
            fold_digest(digest, name.len() as u64),
            |digest, byte| fold_digest(digest, u64::from(byte)),
        )
    });
    (digest >> 32) as u32
}

/// Lazily explored state graph of one model.
///
/// Every question about the model goes through `verify_single_model` on a model that starts in the
/// state of interest. The simulator therefore cannot disagree with the exhaustive checker about
/// what an expression, guard, or transition means. Each answer is computed once per state.
struct ModelExplorer<'m> {
    module: &'m CheckedModule,
    model: &'m CheckedModel,
    forbids_deadlock: bool,
    nodes: Vec<ModelNode>,
    index: HashMap<ModelState, usize>,
}

struct ModelNode {
    state: ModelState,
    /// Target of each transition, or `None` where the guard is false.
    successors: Option<Vec<Option<usize>>>,
    verdict: Option<Result<(), ModelViolation>>,
}

/// A space keeps this name apart from every field that a program can declare.
const FIRED: &str = "sim fired";

impl<'m> ModelExplorer<'m> {
    /// Node 0 is the initial state.
    fn new(module: &'m CheckedModule, model: &'m CheckedModel) -> Self {
        let mut explorer = Self {
            module,
            model,
            forbids_deadlock: model
                .properties
                .iter()
                .any(|p| matches!(p.kind, CheckedModelPropertyKind::NoDeadlock)),
            nodes: Vec::new(),
            index: HashMap::new(),
        };
        let never = explorer.expr(CheckedExprKind::BoolLit(false));
        let (_, initial) = explorer
            .probe(model.state_fields.clone(), vec![explorer.always(never)], vec![])
            .expect("a property that is always false fails in the initial state");
        explorer.intern(initial);
        explorer
    }

    fn intern(&mut self, state: ModelState) -> usize {
        if let Some(&node) = self.index.get(&state) {
            return node;
        }
        let node = self.nodes.len();
        self.index.insert(state.clone(), node);
        self.nodes.push(ModelNode {
            state,
            successors: None,
            verdict: None,
        });
        node
    }

    fn expr(&self, kind: CheckedExprKind) -> CheckedExpr {
        CheckedExpr {
            kind,
            ty: Type::Unknown,
            span: self.model.span,
        }
    }

    fn always(&self, expr: CheckedExpr) -> CheckedModelProperty {
        CheckedModelProperty {
            name: FIRED.to_string(),
            kind: CheckedModelPropertyKind::Always(expr),
            span: self.model.span,
        }
    }

    fn literal(&self, value: &ModelValue) -> CheckedExpr {
        self.expr(match value {
            ModelValue::Int(n) => CheckedExprKind::IntLit(*n),
            ModelValue::Bool(b) => CheckedExprKind::BoolLit(*b),
            ModelValue::Text(s) => CheckedExprKind::StringLit(s.clone()),
            ModelValue::Variant(name) => CheckedExprKind::ChoiceUnit {
                module_id: self.module.id,
                choice_name: String::new(),
                variant_name: name.clone(),
            },
            ModelValue::Record(fields) => CheckedExprKind::RecordLit {
                module_id: self.module.id,
                name: String::new(),
                fields: fields
                    .iter()
                    .map(|(name, value)| (name.clone(), self.literal(value)))
                    .collect(),
            },
        })
    }

    /// State fields that start in the state of `node`.
    fn fields_at(&self, node: usize) -> Vec<CheckedModelStateField> {
        let state = &self.nodes[node].state;
        self.model
            .state_fields
            .iter()
            .map(|field| CheckedModelStateField {
                initial: match state.fields.get(&field.name) {
                    Some(value) => self.literal(value),
                    // A field without a value reads itself before it is set, so it stays unset.
                    None => self.expr(CheckedExprKind::LocalVar(field.name.clone())),
                },
                ..field.clone()
            })
            .collect()
    }

    /// Runs the model checker. Returns the violation and the state that shows it.
    fn probe(
        &self,
        state_fields: Vec<CheckedModelStateField>,
        properties: Vec<CheckedModelProperty>,
        transitions: Vec<CheckedModelTransition>,
    ) -> Option<(ModelViolation, ModelState)> {
        let model = CheckedModel {
            public: false,
            name: self.model.name.clone(),
            state_fields,
            symmetry_groups: Vec::new(),
            properties,
            transitions,
            fairness: ModelFairness::None,
            max_states: None,
            span: self.model.span,
        };
        let ModelVerdict::Violated {
            property,
            detail,
            trace: CounterexampleTrace::Finite { mut steps },
            ..
        } = verify_single_model(self.module, &model).report.verdict
        else {
            return None;
        };
        let state = steps.pop()?.state;
        Some((ModelViolation { property, detail }, state))
    }

    /// Runs one transition from `node`. Returns `None` when its guard is false.
    ///
    /// The probe adds a flag that only the transition sets and claims that the flag stays false. The
    /// violating state is then the successor, even when the transition leaves the state unchanged.
    fn fire(&mut self, node: usize, transition: &CheckedModelTransition) -> Option<usize> {
        let mut fields = self.fields_at(node);
        fields.push(CheckedModelStateField {
            name: FIRED.to_string(),
            ty: Type::Flag,
            initial: self.expr(CheckedExprKind::BoolLit(false)),
            span: self.model.span,
        });
        let mut transition = transition.clone();
        transition.body.push(CheckedStmt {
            kind: CheckedStmtKind::Set {
                name: FIRED.to_string(),
                value: self.expr(CheckedExprKind::BoolLit(true)),
            },
            span: self.model.span,
        });
        let not_fired = self.expr(CheckedExprKind::Unary {
            op: UnaryOp::Not,
            expr: Box::new(self.expr(CheckedExprKind::LocalVar(FIRED.to_string()))),
        });
        let (_, mut successor) =
            self.probe(fields, vec![self.always(not_fired)], vec![transition])?;
        successor.fields.remove(FIRED);
        Some(self.intern(successor))
    }

    fn successors(&mut self, node: usize) -> Vec<Option<usize>> {
        if let Some(known) = &self.nodes[node].successors {
            return known.clone();
        }
        let model = self.model;
        let successors: Vec<Option<usize>> = model
            .transitions
            .iter()
            .map(|transition| self.fire(node, transition))
            .collect();
        self.nodes[node].successors = Some(successors.clone());
        successors
    }

    /// Checks every `always` invariant, then deadlock freedom when the model declares it.
    fn check(&mut self, node: usize) -> Result<(), ModelViolation> {
        if let Some(known) = &self.nodes[node].verdict {
            return known.clone();
        }
        let invariants = self
            .model
            .properties
            .iter()
            .filter(|p| matches!(p.kind, CheckedModelPropertyKind::Always(_)))
            .cloned()
            .collect();
        let verdict = match self.probe(self.fields_at(node), invariants, vec![]) {
            Some((violation, _)) => Err(violation),
            None if self.forbids_deadlock && self.successors(node).iter().all(Option::is_none) => {
                Err(ModelViolation {
                    property: "no deadlock".to_string(),
                    detail: format!(
                        "no transition is enabled in {}",
                        self.nodes[node].state.format_compact()
                    ),
                })
            }
            None => Ok(()),
        };
        self.nodes[node].verdict = Some(verdict.clone());
        verdict
    }

    /// Shortest action sequence to a state that violates `property`, over the states that the
    /// failing trial made known. Crashes drop out, because recovery only returns to earlier states.
    fn shortest_violation(&mut self, property: &str) -> Vec<usize> {
        let mut parents: BTreeMap<usize, Option<(usize, usize)>> = BTreeMap::from([(0, None)]);
        let mut queue = VecDeque::from([0]);
        while let Some(node) = queue.pop_front() {
            if self.check(node).is_err_and(|v| v.property == property) {
                let mut actions = Vec::new();
                let mut current = node;
                while let Some((parent, action)) = parents[&current] {
                    actions.push(action);
                    current = parent;
                }
                actions.reverse();
                return actions;
            }
            let Some(successors) = self.nodes[node].successors.clone() else {
                continue;
            };
            for (action, target) in successors.into_iter().enumerate() {
                if let Some(target) = target
                    && !parents.contains_key(&target)
                {
                    parents.insert(target, Some((node, action)));
                    queue.push_back(target);
                }
            }
        }
        unreachable!("the failing trial reached the violation through known states")
    }

    /// Runs `actions` from the initial state. Stops at the first action that is not enabled.
    fn replay(&mut self, actions: &[usize]) -> (ModelTrace, ModelReplayOutcome) {
        let mut node = 0;
        let mut trace = vec![TraceStep {
            action: None,
            state: self.nodes[node].state.clone(),
        }];
        for (step, &action) in actions.iter().enumerate() {
            let name = self.model.transitions[action].name.clone();
            let Some(next) = self.successors(node)[action] else {
                let step = step + 1;
                return (trace, ModelReplayOutcome::Diverged { step, action: name });
            };
            node = next;
            trace.push(TraceStep {
                action: Some(name),
                state: self.nodes[node].state.clone(),
            });
        }
        let outcome = match self.check(node) {
            Err(violation) => ModelReplayOutcome::Reproduced(violation),
            Ok(()) => ModelReplayOutcome::Passed,
        };
        (trace, outcome)
    }
}

struct ModelTrial {
    actions: usize,
    crashes: usize,
    virtual_ms: u64,
    violation: Option<ModelViolation>,
}

/// Chance that the state reaches the disk after an action.
const CHECKPOINT_PPM: u32 = 500_000;

/// Runs one seeded schedule.
///
/// Every enabled action gets a delay on the virtual clock and the earliest one runs. A dropped
/// action waits one more maximum latency, and a duplicated action runs again if it is still
/// enabled. A crash returns to the last checkpoint, or to the initial state when the checkpoint is
/// torn. All these states are reachable by actions alone, so a violation is always a real one.
fn run_model_trial(
    explorer: &mut ModelExplorer<'_>,
    config: &ModelSimConfig,
    seed: u64,
) -> ModelTrial {
    let faults = &config.faults;
    let latency = (
        faults.min_latency_ms,
        faults.reorder_max_latency_ms.max(faults.min_latency_ms),
    );
    let mut rng = SimRng::derive(seed, STREAM_MODEL, 0);
    let mut clock = SimClock::new();
    let mut trial = ModelTrial {
        actions: 0,
        crashes: 0,
        virtual_ms: 0,
        violation: None,
    };
    let (mut node, mut checkpoint) = (0, 0);
    let mut duplicate = None;
    loop {
        if let Err(violation) = explorer.check(node) {
            trial.violation = Some(violation);
            break;
        }
        if trial.actions + trial.crashes >= config.max_steps {
            break;
        }
        if rng.chance(faults.crash_probability_ppm) {
            if rng.chance(faults.torn_write_ppm) {
                checkpoint = 0;
            }
            node = checkpoint;
            duplicate = None;
            trial.crashes += 1;
            clock.advance_to(clock.now_ms() + rng.between(CRASH_DURATION_MS));
            continue;
        }
        let successors = explorer.successors(node);
        let repeated = duplicate.take().and_then(|action: usize| successors[action]);
        let next = if let Some(target) = repeated {
            target
        } else {
            let mut earliest: Option<(u64, usize, usize)> = None;
            for (action, target) in successors.iter().enumerate() {
                let Some(target) = *target else { continue };
                let mut delay = rng.between(latency);
                if rng.chance(faults.drop_ppm) {
                    delay += latency.1;
                }
                // The tie break is random, so equal delays do not favor early transitions.
                let rank = (delay << 32) | (rng.next_u64() >> 32);
                if earliest.is_none_or(|(best, ..)| rank < best) {
                    earliest = Some((rank, action, target));
                }
            }
            let Some((rank, action, target)) = earliest else {
                break;
            };
            clock.advance_to(clock.now_ms() + (rank >> 32));
            duplicate = rng.chance(faults.duplicate_ppm).then_some(action);
            target
        };
        node = next;
        trial.actions += 1;
        if rng.chance(CHECKPOINT_PPM) {
            checkpoint = node;
        }
    }
    trial.virtual_ms = clock.now_ms();
    trial
}

/// Runs `config.trials` seeded chaos schedules of `model` and stops at the first violation.
///
/// This samples `always` and `no deadlock` properties only. Liveness needs the exhaustive checker,
/// because a finite schedule cannot refute it.
pub fn simulate_clarity_model(
    module: &CheckedModule,
    model: &CheckedModel,
    config: &ModelSimConfig,
) -> ModelSimReport {
    let mut explorer = ModelExplorer::new(module, model);
    let mut report = ModelSimReport {
        module_name: module.name.clone(),
        model_name: model.name.clone(),
        span: model.span,
        trials_run: 0,
        trials_passed: 0,
        actions_run: 0,
        crashes: 0,
        distinct_states: 0,
        virtual_ms: 0,
        failure: None,
    };
    for trial in 0..config.trials {
        let seed = SimRng::derive(config.seed, STREAM_TRIAL, trial as u64).next_u64();
        let run = run_model_trial(&mut explorer, config, seed);
        report.trials_run += 1;
        report.actions_run += run.actions;
        report.crashes += run.crashes;
        report.virtual_ms += run.virtual_ms;
        let Some(violation) = run.violation else {
            report.trials_passed += 1;
            continue;
        };
        let actions = explorer.shortest_violation(&violation.property);
        let (shrunk_trace, outcome) = explorer.replay(&actions);
        let ModelReplayOutcome::Reproduced(violation) = outcome else {
            unreachable!("the shortest sequence ends in a violation");
        };
        let token = ModelReplayToken {
            model: model_fingerprint(module, model),
            actions,
        };
        report.failure = Some(ModelSimFailure {
            trial,
            seed,
            violation,
            original_steps: run.actions + run.crashes,
            shrunk_trace,
            replay_token: token.encode(),
        });
        break;
    }
    report.distinct_states = explorer.nodes.len();
    report
}

/// Simulates every `model` declaration in `program`.
pub fn simulate_program_models(
    program: &CheckedProgram,
    config: &ModelSimConfig,
) -> Vec<ModelSimReport> {
    program
        .modules
        .iter()
        .flat_map(|module| module.models.iter().map(move |model| (module, model)))
        .map(|(module, model)| simulate_clarity_model(module, model, config))
        .collect()
}

/// Runs the action sequence in `token` against the matching model of `program`.
pub fn replay_clarity_model_token(
    program: &CheckedProgram,
    token: &str,
) -> Result<ModelReplay, String> {
    let ModelReplayToken {
        model: fingerprint,
        actions,
    } = ModelReplayToken::decode(token)?;
    let (module, model) = program
        .modules
        .iter()
        .flat_map(|module| module.models.iter().map(move |model| (module, model)))
        .find(|(module, model)| model_fingerprint(module, model) == fingerprint)
        .ok_or_else(|| {
            format!(
                "replay token '{token}' does not match any model in '{}'. It identifies a model by \
                 its module, name, and transition list, so renaming one of them invalidates it",
                program.config.name
            )
        })?;
    if actions.iter().any(|&action| action >= model.transitions.len()) {
        return Err(format!(
            "invalid model simulation replay token '{token}': unknown transition"
        ));
    }
    let (trace, outcome) = ModelExplorer::new(module, model).replay(&actions);
    Ok(ModelReplay {
        module_name: module.name.clone(),
        model_name: model.name.clone(),
        span: model.span,
        trace,
        outcome,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: NodeId = NodeId(0);
    const B: NodeId = NodeId(1);
    const ALWAYS: u32 = 1_000_000;

    fn net(config: FaultConfig, selection: FaultSelection) -> SimNet<&'static str, &'static str> {
        SimNet::new(7, config, selection, 2, 2)
    }

    fn except(indices: &[usize]) -> FaultSelection {
        FaultSelection::AllExcept(indices.iter().copied().collect())
    }

    fn drain(net: &mut SimNet<&'static str, &'static str>) -> Vec<(u64, &'static str)> {
        let mut seen = Vec::new();
        while let Some(event) = net.next_event() {
            if let SimEvent::Deliver { msg, .. } | SimEvent::Timer { timer: msg, .. } = event {
                seen.push((net.now_ms(), msg));
            }
        }
        seen
    }

    // Clock, PRNG, tokens -----------------------------------------------------

    #[test]
    fn clock_never_moves_backwards() {
        let mut clock = SimClock::new();
        clock.advance_to(10);
        clock.advance_to(4);
        assert_eq!(clock.now_ms(), 10);
    }

    #[test]
    fn rng_matches_published_splitmix64_vector() {
        let mut rng = SimRng::new(1_234_567);
        assert_eq!(rng.next_u64(), 6_457_827_717_110_365_317);
        assert_eq!(rng.next_u64(), 3_203_168_211_198_807_973);
    }

    #[test]
    fn rng_respects_bounds_and_certain_chances() {
        let mut rng = SimRng::new(9);
        assert!((0..1_000).all(|_| rng.gen_range(7) < 7));
        assert_eq!(rng.gen_range(0), 0);
        assert!((0..1_000).all(|_| !rng.chance(0) && rng.chance(ALWAYS)));
    }

    #[test]
    fn replay_token_round_trips_masks_wider_than_64_faults() {
        let token = SimReplayToken {
            seed: 0xdead_beef,
            steps: 321,
            disabled: [0, 5, 64, 130].into_iter().collect(),
        };
        let text = token.encode();
        assert_eq!(
            text,
            "clr1_sim_deadbeef_321_400000000000000010000000000000021"
        );
        assert_eq!(text.parse(), Ok(token));
    }

    #[test]
    fn replay_token_rejects_malformed_text() {
        for text in [
            "",
            "clr1_lin_1_2_0",
            "clr1_sim_1_2",
            "clr1_sim_1_2_",
            "clr1_sim_1_2_g",
            "clr1_sim_1_2_0_0",
            "clr1_sim_+1_2_0",
            "clr1_sim_1_2_00",
            "clr1_sim_1ffffffffffffffff_2_0",
        ] {
            assert!(SimReplayToken::decode(text).is_err(), "accepted '{text}'");
        }
    }

    // Disk --------------------------------------------------------------------

    #[test]
    fn disk_crash_keeps_only_fsynced_data() {
        let mut disk = SimDisk::new();
        disk.write("kept", "old");
        disk.write("deleted", "still here");
        disk.fsync();
        disk.write("kept", "new");
        disk.write("lost", "value");
        disk.delete("deleted");
        assert_eq!(disk.read("kept"), Some(b"new".as_slice()));
        assert_eq!(disk.read("deleted"), None);
        assert_eq!(disk.keys(), ["kept", "lost"]);

        assert_eq!(disk.crash(&mut SimRng::new(1), 0), None);
        assert_eq!(disk.read("kept"), Some(b"old".as_slice()));
        assert_eq!(disk.read("deleted"), Some(b"still here".as_slice()));
        assert_eq!(disk.read("lost"), None);
        assert!(!disk.has_pending_writes());
    }

    #[test]
    fn torn_write_damages_one_in_flight_write_only() {
        for seed in 0..50 {
            let mut disk = SimDisk::new();
            disk.write("synced", "safe");
            disk.fsync();
            disk.write("a", "aaaa");
            disk.write("b", "bbbb");
            let torn = disk.crash(&mut SimRng::new(seed), ALWAYS).expect("torn");
            let survived = disk.read(&torn).expect("a prefix survives");
            assert!(survived.len() < 4);
            assert_eq!(disk.read("synced"), Some(b"safe".as_slice()));
            assert_eq!(disk.keys().len(), 2);
        }
    }

    #[test]
    fn recovery_discards_a_torn_record_and_everything_after_it() {
        let entry = |epoch| LogEntry {
            epoch,
            command: Command::Put {
                op_id: 4,
                key: "a|b".to_string(),
                value: -3,
            },
        };
        let mut server = KvServer::new(SimRng::new(0));
        server.append(entry(1));
        server.append(entry(2));
        server.append(entry(3));
        let mut damaged = entry(2).to_record();
        damaged.pop();
        server.disk.write(wal_key(2), damaged);
        server.disk.fsync();

        let recovered = KvServer::recover(server.disk, SimRng::new(0));
        assert_eq!(recovered.log, [entry(1)]);
        assert_eq!(recovered.disk.keys(), [wal_key(1)]);
    }

    // Network -----------------------------------------------------------------

    #[test]
    fn events_at_the_same_time_keep_send_order() {
        let mut net = net(FaultConfig::fault_free(), FaultSelection::all());
        net.set_timer(A, 5, "late");
        net.send(A, B, "first");
        net.send(B, A, "second");
        net.set_timer(A, 1, "third");
        assert_eq!(
            drain(&mut net),
            [(1, "first"), (1, "second"), (1, "third"), (5, "late")]
        );
    }

    #[test]
    fn partitions_block_the_requested_directions_until_healed() {
        let mut net = net(FaultConfig::fault_free(), FaultSelection::all());
        net.partition_one_way(A, B);
        net.send(A, B, "blocked");
        net.send(B, A, "open");
        assert_eq!(drain(&mut net), [(1, "open")]);

        net.send(B, A, "in flight when cut");
        net.partition(A, B);
        net.send(B, A, "blocked");
        assert_eq!(drain(&mut net), []);

        net.heal(A, B);
        net.send(A, B, "healed");
        assert_eq!(drain(&mut net).len(), 1);
    }

    #[test]
    fn crash_cancels_timers_and_loses_arriving_packets() {
        let mut net = net(FaultConfig::fault_free(), FaultSelection::all());
        net.set_timer(A, 3, "old timer");
        net.send(B, A, "lost");
        net.crash(A);
        assert_eq!(drain(&mut net), []);
        net.restart(A);
        net.set_timer(A, 3, "new timer");
        assert_eq!(drain(&mut net).len(), 1);
    }

    #[test]
    fn packet_faults_apply_and_can_be_disabled_by_index() {
        let dropping = FaultConfig {
            drop_ppm: ALWAYS,
            ..FaultConfig::fault_free()
        };
        let mut lossy = net(dropping, except(&[1]));
        lossy.send(A, B, "zero");
        lossy.send(A, B, "one");
        lossy.send(A, B, "two");
        assert_eq!(drain(&mut lossy), [(1, "one")]);
        assert_eq!(fault_indices(lossy.injected_faults()), [0, 2]);
        assert_eq!(*lossy.disabled_faults(), [1].into_iter().collect());

        let mut one_drop = net(dropping, FaultSelection::Only([1].into_iter().collect()));
        for msg in ["zero", "one", "two"] {
            one_drop.send(A, B, msg);
        }
        assert_eq!(drain(&mut one_drop), [(1, "zero"), (1, "two")]);

        let duplicating = FaultConfig {
            duplicate_ppm: ALWAYS,
            ..FaultConfig::fault_free()
        };
        let mut doubled = net(duplicating, FaultSelection::all());
        doubled.send(A, B, "twice");
        assert_eq!(drain(&mut doubled), [(1, "twice"), (1, "twice")]);
    }

    #[test]
    fn latency_jitter_reorders_packets() {
        let jitter = FaultConfig {
            reorder_max_latency_ms: 50,
            ..FaultConfig::fault_free()
        };
        let mut net = net(jitter, FaultSelection::all());
        let sent = ["a", "b", "c", "d", "e", "f"];
        for msg in sent {
            net.send(A, B, msg);
        }
        let mut received: Vec<_> = drain(&mut net).into_iter().map(|(_, msg)| msg).collect();
        assert_ne!(received, sent);
        received.sort_unstable();
        assert_eq!(received, sent);
    }

    #[test]
    fn disabling_a_crash_also_removes_its_restart() {
        let crashing = FaultConfig {
            crash_probability_ppm: ALWAYS,
            ..FaultConfig::fault_free()
        };
        let kinds = |selection: FaultSelection| {
            let mut net = net(crashing, selection);
            net.set_timer(A, 5, "tick");
            net.set_timer(B, 200, "end");
            while net.next_event().is_some() && net.now_ms() < 200 {}
            net.injected_faults()
                .iter()
                .map(|fault| (fault.index, fault.event.kind()))
                .collect::<Vec<_>>()
        };
        let with_crash = kinds(FaultSelection::all());
        assert_eq!(with_crash[0], (0, "crash"));
        assert!(with_crash.contains(&(0, "restart")));
        let without_crash = kinds(except(&[0]));
        assert!(without_crash.iter().all(|(index, _)| *index != 0));
    }

    // Structured concurrency --------------------------------------------------

    fn sleeper<'a>(
        delay_ms: u64,
        value: u32,
    ) -> impl FnMut(&mut TaskContext<'a, u32>) -> TaskStep<u32> {
        let mut slept = false;
        move |_| {
            if slept {
                return TaskStep::Done(value);
            }
            slept = true;
            TaskStep::Sleep(delay_ms)
        }
    }

    #[test]
    fn join_all_returns_outcomes_in_argument_order() {
        let mut runtime = SimRuntime::new(3, 100);
        let slow = runtime.spawn(sleeper(30, 1));
        let fast = runtime.spawn(sleeper(10, 2));
        assert_eq!(
            runtime.join_all(&[slow, fast]),
            [TaskOutcome::Completed(1), TaskOutcome::Completed(2)]
        );
        assert_eq!(runtime.now_ms(), 30);
    }

    #[test]
    fn parent_completes_only_after_its_forked_children() {
        let mut runtime = SimRuntime::new(3, 100);
        let parent = runtime.spawn(|context: &mut TaskContext<'_, u32>| {
            context.fork(sleeper(25, 1));
            context.fork(sleeper(40, 2));
            TaskStep::Done(9)
        });
        assert_eq!(runtime.join_all(&[parent]), [TaskOutcome::Completed(9)]);
        assert_eq!(runtime.now_ms(), 40);
    }

    #[test]
    fn race_cancels_losers_and_their_children() {
        for seed in 0..20 {
            let side_effects = SimChannel::new(4);
            let sink = side_effects.clone();
            let mut runtime = SimRuntime::new(seed, 100);
            let loser = runtime.spawn(move |context: &mut TaskContext<'_, u32>| {
                let sink = sink.clone();
                let mut slept = false;
                context.fork(move |_| {
                    if !slept {
                        slept = true;
                        return TaskStep::Sleep(50);
                    }
                    sink.try_send("child ran").expect("room");
                    TaskStep::Done(0)
                });
                TaskStep::Done(1)
            });
            let winner = runtime.spawn(sleeper(10, 2));
            let bystander = runtime.spawn(sleeper(60, 3));

            assert_eq!(
                runtime.race(&[loser, winner]),
                TaskOutcome::Completed((winner, 2))
            );
            assert_eq!(runtime.outcome(loser), Some(&TaskOutcome::Cancelled));
            assert_eq!(runtime.join_all(&[bystander]), [TaskOutcome::Completed(3)]);
            assert!(side_effects.is_empty(), "a cancelled child ran");
        }
    }

    #[test]
    fn channel_reports_full_empty_and_closed() {
        let channel = SimChannel::new(2);
        assert_eq!(channel.try_recv(), Err(TryRecvError::Empty));
        assert_eq!(channel.try_send(1), Ok(()));
        assert_eq!(channel.try_send(2), Ok(()));
        assert_eq!(channel.try_send(3), Err(TrySendError::Full(3)));
        assert_eq!((channel.len(), channel.capacity()), (2, 2));
        channel.close();
        assert_eq!(channel.try_send(4), Err(TrySendError::Closed(4)));
        assert_eq!(channel.try_recv(), Ok(1));
        assert_eq!(channel.try_recv(), Ok(2));
        assert_eq!(channel.try_recv(), Err(TryRecvError::Closed));
    }

    /// Sends 0..20 through a channel of capacity 2. Returns the sum, trace, and blocked send count.
    fn run_pipeline(seed: u64) -> (Vec<TaskOutcome<u32>>, Vec<TaskTraceEntry>, usize) {
        let channel = SimChannel::new(2);
        let blocked_sends = Rc::new(RefCell::new(0));
        let mut runtime = SimRuntime::new(seed, 10_000);
        let (output, blocked) = (channel.clone(), Rc::clone(&blocked_sends));
        let mut next = 0;
        let producer = runtime.spawn(move |_: &mut TaskContext<'_, u32>| {
            if next == 20 {
                output.close();
                return TaskStep::Done(next);
            }
            match output.try_send(next) {
                Ok(()) => {
                    next += 1;
                    TaskStep::Continue
                }
                Err(_) => {
                    *blocked.borrow_mut() += 1;
                    TaskStep::Blocked
                }
            }
        });
        let mut received = Vec::new();
        let consumer = runtime.spawn(move |context: &mut TaskContext<'_, u32>| {
            assert!(channel.len() <= channel.capacity());
            match channel.try_recv() {
                Ok(value) => {
                    received.push(value);
                    TaskStep::Sleep(context.rng().gen_range(4))
                }
                Err(TryRecvError::Empty) => TaskStep::Blocked,
                Err(TryRecvError::Closed) => {
                    assert_eq!(received, (0..20).collect::<Vec<_>>());
                    TaskStep::Done(received.iter().sum())
                }
            }
        });
        let outcomes = runtime.join_all(&[producer, consumer]);
        let blocked = *blocked_sends.borrow();
        (outcomes, runtime.trace().to_vec(), blocked)
    }

    #[test]
    fn bounded_channel_applies_backpressure_without_losing_values() {
        for seed in 0..20 {
            let (outcomes, _, blocked) = run_pipeline(seed);
            assert_eq!(
                outcomes,
                [TaskOutcome::Completed(20), TaskOutcome::Completed(190)]
            );
            assert!(blocked > 0, "the producer never waited");
        }
    }

    #[test]
    fn runtime_schedule_depends_only_on_the_seed() {
        assert_eq!(run_pipeline(11), run_pipeline(11));
        assert_ne!(run_pipeline(11).1, run_pipeline(12).1);
    }

    #[test]
    fn runtime_reports_deadlock_and_livelock() {
        let mut stuck = SimRuntime::<u32>::new(1, 100);
        let blocked = stuck.spawn(|_| TaskStep::Blocked);
        assert_eq!(stuck.join_all(&[blocked]), [TaskOutcome::Deadlocked]);

        let mut spinning = SimRuntime::<u32>::new(1, 100);
        let spinner = spinning.spawn(|_| TaskStep::Continue);
        assert_eq!(spinning.race(&[spinner]), TaskOutcome::StepLimitReached);
        assert_eq!(spinning.trace().len(), 100);
    }

    // Oracle ------------------------------------------------------------------

    fn put(value: i64) -> KvOp {
        KvOp::Put {
            key: "x".to_string(),
            value,
        }
    }

    fn get() -> KvOp {
        KvOp::Get {
            key: "x".to_string(),
        }
    }

    #[test]
    fn recorder_ignores_duplicate_completions() {
        let mut recorder = SimHistoryRecorder::new();
        let write = recorder.invoke(0, put(1), 1);
        assert!(recorder.complete(write, KvResp::Ack, 3));
        assert!(!recorder.complete(write, KvResp::Value(None), 9));
        assert!(!recorder.complete(7, KvResp::Ack, 9));
        assert_eq!(recorder.history()[0].return_time, Some(3));
        assert!(matches!(
            recorder.check(&KvSpec, 0),
            LinearizabilityVerdict::Linearizable { .. }
        ));
    }

    #[test]
    fn stale_read_counterexample_keeps_the_write_it_observed() {
        let mut recorder = SimHistoryRecorder::new();
        for (op, resp, at_ms) in [
            (put(1), KvResp::Ack, 0),
            (get(), KvResp::Value(Some(1)), 10),
            (put(2), KvResp::Ack, 20),
            (get(), KvResp::Value(Some(1)), 30),
        ] {
            let id = recorder.invoke(0, op, at_ms);
            recorder.complete(id, resp, at_ms + 5);
        }
        let counterexample = explainable_counterexample(&KvSpec, recorder.history()).unwrap();
        let ids: Vec<usize> = counterexample.iter().map(|call| call.id).collect();
        assert_eq!(ids, [0, 2, 3]);
    }

    // Replicated key-value cluster --------------------------------------------

    fn counterexample_of(failure: &SimTrialFailure<KvOp, KvResp>) -> &[OpCall<KvOp, KvResp>] {
        match &failure.kind {
            SimFailureKind::NonLinearizable { counterexample } => counterexample,
            other => panic!("expected a linearizability violation, got {other:?}"),
        }
    }

    /// Checks shrinking, minimality, and exact replay for one failure.
    fn assert_shrunk_and_replayable(
        sim: &KvClusterSim,
        config: &SimVerifyConfig,
        failure: &SimTrialFailure<KvOp, KvResp>,
    ) {
        assert!(failure.shrunk_faults.len() < failure.original_faults.len());
        assert!(failure.is_minimal);

        let replay = replay_simulation(sim, config, &failure.replay_token).unwrap();
        assert_eq!(replay.run, failure.shrunk_run);
        assert_eq!(replay.outcome, SimOutcome::Failed(failure.kind.clone()));

        let needed = fault_indices(&failure.shrunk_faults);
        for removed in &needed {
            let others = needed.iter().filter(|index| *index != removed).copied();
            let schedule = config.schedule(
                failure.seed,
                config.max_steps,
                FaultSelection::Only(others.collect()),
            );
            assert_eq!(
                judge::<KvClusterSim>(&KvSpec, &sim.run(&schedule), 0),
                SimOutcome::Passed,
                "fault {removed} is not needed for the failure"
            );
        }
    }

    #[test]
    fn correct_cluster_is_linearizable_under_every_fault_kind() {
        let sim = KvClusterSim::new(KvBugMode::None);
        let config = SimVerifyConfig::default();
        let report = verify_simulation(&sim, &config);
        assert_eq!(report.failure, None);
        assert_eq!(report.inconclusive_seeds, []);
        assert!(report.all_passed());
        assert_eq!(report.trials_passed, 100);

        for kind in [
            "drop",
            "duplicate",
            "delay",
            "partition",
            "heal",
            "crash",
            "restart",
            "torn_write",
        ] {
            assert!(
                report.fault_counts.contains_key(kind),
                "no {kind} fault was injected"
            );
        }
        assert!(
            report.completed_ops > 9 * report.pending_ops,
            "too few operations completed: {report:?}"
        );
    }

    #[test]
    fn cluster_completes_every_operation_without_faults() {
        let config = SimVerifyConfig {
            trials: 5,
            faults: FaultConfig::fault_free(),
            ..SimVerifyConfig::default()
        };
        let report = verify_simulation(&KvClusterSim::new(KvBugMode::None), &config);
        assert!(report.all_passed());
        assert_eq!((report.completed_ops, report.pending_ops), (5 * 24, 0));
        assert!(report.fault_counts.is_empty());
    }

    #[test]
    fn skipped_fsync_is_caught_as_a_lost_write() {
        let sim = KvClusterSim::new(KvBugMode::SkipFsync);
        let config = SimVerifyConfig {
            trials: 1_000,
            ..SimVerifyConfig::default()
        };
        let failure = verify_simulation(&sim, &config).failure.expect("caught");
        assert_shrunk_and_replayable(&sim, &config, &failure);
        assert!(
            failure
                .shrunk_faults
                .iter()
                .any(|fault| fault.event.kind() == "crash"),
            "page cache loss needs a crash: {:?}",
            failure.shrunk_faults
        );
        let counterexample = counterexample_of(&failure);
        assert!(
            counterexample.iter().any(|call| matches!(call.op, KvOp::Put { .. }))
                || counterexample
                    .iter()
                    .any(|call| matches!(call.resp, Some(KvResp::Value(Some(_))))),
            "expected a lost write or vanished value in counterexample: {:?}",
            counterexample
        );
    }

    #[test]
    fn unfenced_leader_read_is_caught_as_a_stale_read() {
        let sim = KvClusterSim::new(KvBugMode::StaleLeaderRead);
        let config = SimVerifyConfig {
            trials: 1_000,
            ..SimVerifyConfig::default()
        };
        let failure = verify_simulation(&sim, &config).failure.expect("caught");
        assert_shrunk_and_replayable(&sim, &config, &failure);
        assert!(
            failure
                .shrunk_faults
                .iter()
                .all(|fault| fault.event.kind() != "torn_write")
        );
        assert!(counterexample_of(&failure).len() >= 2);
    }

    #[test]
    fn invariant_violation_is_caught_shrunk_and_replayed() {
        let sim = KvClusterSim {
            check_replica_agreement: true,
            ..KvClusterSim::new(KvBugMode::SkipFsync)
        };
        // Clients that rarely read leave many lost writes visible only to the invariant.
        let base = SimVerifyConfig {
            trials: 1,
            ..SimVerifyConfig::default()
        };
        let (config, failure) = (0..1_000)
            .map(|seed| SimVerifyConfig {
                seed,
                ..base.clone()
            })
            .find_map(|config| {
                let failure = verify_simulation(&sim, &config).failure?;
                matches!(failure.kind, SimFailureKind::InvariantViolated(_))
                    .then_some((config, failure))
            })
            .expect("caught");
        assert_shrunk_and_replayable(&sim, &config, &failure);
        assert!(matches!(
            &failure.kind,
            SimFailureKind::InvariantViolated(violation) if violation.name == "replica_agreement"
        ));
    }

    #[test]
    fn same_schedule_gives_an_identical_run() {
        let sim = KvClusterSim::new(KvBugMode::None);
        let config = SimVerifyConfig::default();
        for seed in 0..10 {
            let schedule = config.schedule(seed, config.max_steps, FaultSelection::all());
            assert_eq!(sim.run(&schedule), sim.run(&schedule));
        }
        let digest = |seed| {
            sim.run(&config.schedule(seed, config.max_steps, FaultSelection::all()))
                .digest
        };
        assert_ne!(digest(1), digest(2));
    }

    #[test]
    fn checker_limit_is_reported_as_inconclusive() {
        let config = SimVerifyConfig {
            trials: 3,
            max_linearize_states: 1,
            ..SimVerifyConfig::default()
        };
        let report = verify_simulation(&KvClusterSim::new(KvBugMode::None), &config);
        assert_eq!(report.inconclusive_seeds.len(), 3);
        assert!(!report.all_passed());
    }

    // Model chaos simulator ---------------------------------------------------

    fn checked(source: &str) -> CheckedProgram {
        match crate::compile_source("chaos", source, &[crate::ast::Target::Rust]) {
            Ok((_, program)) => program,
            Err((sources, diags)) => {
                panic!("{}", crate::diagnostics::render_diagnostics(&diags, &sources))
            }
        }
    }

    /// The bug needs two `add` actions. `noise` only makes failing schedules longer.
    fn counter(add_guard: &str) -> CheckedProgram {
        checked(&format!(
            r#"
model Counter {{
    state {{
        count: Integer = 0
        noisy: Boolean = false
    }}
    always "at most one": count <= 1
    transition noise {{ set noisy to not noisy }}
    transition add when {add_guard} {{ set count to count + 1 }}
}}
function main() {{ print("ok") }}
"#
        ))
    }

    fn actions(trace: &[TraceStep<ModelState, String>]) -> Vec<&str> {
        trace.iter().filter_map(|s| s.action.as_deref()).collect()
    }

    #[test]
    fn model_violation_is_shrunk_and_replayed_exactly() {
        let program = counter("count < 5");
        let config = ModelSimConfig::default();
        let reports = simulate_program_models(&program, &config);
        assert_eq!(reports, simulate_program_models(&program, &config));

        let failure = reports[0].failure.as_ref().expect("caught");
        assert_eq!(failure.violation.property, "at most one");
        assert_eq!(actions(&failure.shrunk_trace), ["add", "add"]);
        assert!(failure.original_steps >= 2);
        assert!(failure.replay_token.starts_with("clr1_sim_model_"));
        assert!(failure.replay_token.ends_with("_1x2"));

        let replay = replay_clarity_model_token(&program, &failure.replay_token).unwrap();
        assert_eq!(replay.trace, failure.shrunk_trace);
        assert_eq!(
            replay.outcome,
            ModelReplayOutcome::Reproduced(failure.violation.clone())
        );
        let ModelVerdict::Violated {
            property,
            trace: CounterexampleTrace::Finite { steps },
            ..
        } = &crate::formal::model::verify_program_models(&program)[0]
            .report
            .verdict
        else {
            panic!("the exhaustive checker must agree");
        };
        assert_eq!((property, steps), (&failure.violation.property, &failure.shrunk_trace));
    }

    #[test]
    fn model_token_shows_that_a_fix_works() {
        let broken = counter("count < 5");
        let token = simulate_program_models(&broken, &ModelSimConfig::default())[0]
            .failure
            .clone()
            .expect("caught")
            .replay_token;
        let fixed = counter("count < 1");
        assert_eq!(
            replay_clarity_model_token(&fixed, &token).unwrap().outcome,
            ModelReplayOutcome::Diverged {
                step: 2,
                action: "add".to_string()
            }
        );
    }

    #[test]
    fn correct_model_passes_under_every_fault_profile() {
        let program = counter("count < 1");
        for profile in FaultProfile::ALL {
            let config = ModelSimConfig {
                faults: profile.config(),
                ..ModelSimConfig::default()
            };
            let report = &simulate_program_models(&program, &config)[0];
            assert_eq!(report.failure, None);
            assert_eq!((report.trials_run, report.trials_passed), (100, 100));
            assert_eq!(report.distinct_states, 4);
            assert!(report.crashes > 0 && report.virtual_ms > 0);
            assert_eq!(report.actions_run + report.crashes, 100 * 200);
        }
    }

    #[test]
    fn model_deadlock_and_bad_initial_state_are_caught() {
        let program = checked(
            r#"
model Stuck {
    state { left: Integer = 2 }
    no deadlock
    transition use when left > 0 { set left to left - 1 }
}
model Born {
    state { broken: Boolean = true }
    always "starts clean": not broken
    transition repair { set broken to false }
}
function main() { print("ok") }
"#,
        );
        let reports = simulate_program_models(&program, &ModelSimConfig::default());
        let stuck = reports[0].failure.as_ref().expect("deadlock");
        assert_eq!(stuck.violation.property, "no deadlock");
        assert_eq!(actions(&stuck.shrunk_trace), ["use", "use"]);
        let born = reports[1].failure.as_ref().expect("initial state");
        assert!(born.replay_token.ends_with("_init"));
        for failure in [stuck, born] {
            let replay = replay_clarity_model_token(&program, &failure.replay_token).unwrap();
            assert_eq!(replay.trace, failure.shrunk_trace);
        }
    }

    #[test]
    fn model_tokens_reject_foreign_and_malformed_text() {
        let program = counter("count < 5");
        let fingerprint = model_fingerprint(&program.modules[0], &program.modules[0].models[0]);
        for bad in [
            "clr1_sim_1_2_0".to_string(),
            "clr1_sim_model_".to_string(),
            "clr1_sim_model_00000000_1".to_string(),
            format!("clr1_sim_model_{fingerprint:08x}_"),
            format!("clr1_sim_model_{fingerprint:08x}_1-1"),
            format!("clr1_sim_model_{fingerprint:08x}_9"),
            format!("clr1_sim_model_{fingerprint:08x}_1x99999999999"),
        ] {
            assert!(replay_clarity_model_token(&program, &bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn correct_cluster_passes_under_every_fault_profile() {
        for profile in FaultProfile::ALL {
            assert_eq!(FaultProfile::parse_name(profile.as_str()), Some(profile));
            let config = SimVerifyConfig {
                faults: profile.config(),
                ..SimVerifyConfig::default()
            };
            let report = verify_simulation(&KvClusterSim::new(KvBugMode::None), &config);
            assert!(report.all_passed(), "{}: {report:?}", profile.as_str());
        }
    }
}
