//! Deterministic virtual-clock async runtime and structured `race` primitives (`clarity:async`).
//! Mirrors and extends deterministic task scheduling so tests can verify races, timeouts, and
//! virtual sleeps in 0 ms wall-clock time while production mode uses real wall time.

use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

static DETERMINISTIC: AtomicBool = AtomicBool::new(false);
static VIRTUAL_CLOCK_MS: AtomicI64 = AtomicI64::new(0);

pub fn set_deterministic(enabled: bool) -> bool {
    DETERMINISTIC.store(enabled, Ordering::SeqCst);
    if enabled {
        VIRTUAL_CLOCK_MS.store(0, Ordering::SeqCst);
    }
    enabled
}

pub fn is_deterministic() -> bool {
    DETERMINISTIC.load(Ordering::SeqCst)
}

pub fn now_ms() -> i64 {
    if is_deterministic() {
        VIRTUAL_CLOCK_MS.load(Ordering::SeqCst)
    } else {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_millis() as i64)
            .unwrap_or(0)
    }
}

pub fn advance_clock_ms(ms: i64) -> i64 {
    VIRTUAL_CLOCK_MS.fetch_add(ms.max(0), Ordering::SeqCst) + ms.max(0)
}

pub fn set_clock_ms(ms: i64) {
    VIRTUAL_CLOCK_MS.store(ms.max(0), Ordering::SeqCst);
}

pub fn sleep_ms(ms: i64) -> i64 {
    let clamped = ms.max(0);
    if is_deterministic() {
        advance_clock_ms(clamped)
    } else {
        if clamped > 0 {
            std::thread::sleep(Duration::from_millis(clamped as u64));
        }
        now_ms()
    }
}

/// Race two delayed branches `(label_a, delay_a_ms)` vs `(label_b, delay_b_ms)`.
/// In deterministic mode, selects the lower delay in 0 real ms and advances virtual time.
pub fn race_two(label_a: &str, delay_a_ms: i64, label_b: &str, delay_b_ms: i64) -> String {
    let da = delay_a_ms.max(0);
    let db = delay_b_ms.max(0);
    let (winner, min_delay) = if da <= db {
        (label_a.to_string(), da)
    } else {
        (label_b.to_string(), db)
    };
    if is_deterministic() {
        advance_clock_ms(min_delay);
    } else if min_delay > 0 {
        std::thread::sleep(Duration::from_millis(min_delay as u64));
    }
    winner
}

/// Race a list of `(label, delay_ms)` tasks with a `timeout_ms` deadline.
/// Returns `Ok(winning_label)` if the fastest branch completes within `timeout_ms`,
/// otherwise `Err("timeout")` (advancing virtual clock to `timeout_ms` in deterministic mode).
pub fn race_with_timeout(entries: &[(String, i64)], timeout_ms: i64) -> Result<String, String> {
    let deadline = timeout_ms.max(0);
    let mut best: Option<(i64, &str)> = None;
    for (label, delay) in entries {
        let d = (*delay).max(0);
        match best {
            None => best = Some((d, label.as_str())),
            Some((bd, _)) if d < bd => best = Some((d, label.as_str())),
            _ => {}
        }
    }
    match best {
        Some((d, label)) if d <= deadline => {
            if is_deterministic() {
                advance_clock_ms(d);
            } else if d > 0 {
                std::thread::sleep(Duration::from_millis(d as u64));
            }
            Ok(label.to_string())
        }
        _ => {
            if is_deterministic() {
                advance_clock_ms(deadline);
            } else if deadline > 0 {
                std::thread::sleep(Duration::from_millis(deadline as u64));
            }
            Err(format!("timeout after {deadline}ms"))
        }
    }
}

/// Run a scoped parallel batch of `(label, delay_ms)` entries and return all labels in order.
/// In deterministic mode advances virtual time by `max(delays)` in 0 real ms.
pub fn parallel_all(entries: &[(String, i64)]) -> Vec<String> {
    let max_delay = entries.iter().map(|(_, d)| (*d).max(0)).max().unwrap_or(0);
    if is_deterministic() {
        advance_clock_ms(max_delay);
    } else if max_delay > 0 {
        std::thread::sleep(Duration::from_millis(max_delay as u64));
    }
    entries.iter().map(|(l, _)| l.clone()).collect()
}
