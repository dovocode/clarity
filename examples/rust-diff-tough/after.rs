use std::collections::HashMap;

macro_rules! guard_positive {
    ($val:expr) => {
        if $val <= 0 {
            return Err(LimiterError::InvalidConfig("value must be positive".to_string()));
        }
    };
    ($val:expr, $msg:expr) => {
        if $val <= 0 {
            return Err(LimiterError::InvalidConfig($msg.to_string()));
        }
    };
}

#[derive(Debug, Clone)]
pub enum CircuitState {
    Closed { failures: i64 },
    HalfOpen { probes_in_flight: i64, successes: i64 },
    Open { retry_after_ms: i64, open_count: i64 },
}

#[derive(Debug, Clone)]
pub enum LimiterError {
    InvalidConfig(String),
    CircuitOpen { retry_after_ms: i64 },
    ProbeLimitReached { max_probes: i64 },
    QuotaExceeded { tenant: String, remaining: i64 },
    BurstLimitExceeded { cost: i64, max_burst: i64 },
    UnknownTenant(String),
}

#[derive(Debug, Clone)]
pub struct BucketConfig {
    pub capacity: i64,
    pub refill_per_sec: i64,
    pub failure_threshold: i64,
    pub max_half_open_probes: i64,
    pub max_burst_cost: i64,
}

#[derive(Debug, Clone)]
pub struct Decision {
    pub allowed: bool,
    pub remaining: i64,
    pub backoff_ms: i64,
}

pub fn compute_backoff_ms(open_count: i64, base_ms: i64, max_ms: i64) -> i64 {
    let mut delay = base_ms;
    for _ in 0..open_count {
        delay = delay * 2;
        if delay >= max_ms {
            return max_ms;
        }
    }
    delay
}

pub fn evaluate_transition(
    state: CircuitState,
    succeeded: bool,
    now_ms: i64,
    failure_threshold: i64,
) -> CircuitState {
    match state {
        CircuitState::Closed { failures } if succeeded => CircuitState::Closed { failures: 0 },
        CircuitState::Closed { failures } if failures + 1 >= failure_threshold => {
            let backoff = compute_backoff_ms(1, 5000, 120000);
            CircuitState::Open {
                retry_after_ms: now_ms + backoff,
                open_count: 1,
            }
        }
        CircuitState::Closed { failures } => CircuitState::Closed {
            failures: failures + 1,
        },
        CircuitState::HalfOpen { probes_in_flight, successes } if succeeded => {
            if successes + 1 >= 3 {
                CircuitState::Closed { failures: 0 }
            } else {
                CircuitState::HalfOpen {
                    probes_in_flight: probes_in_flight - 1,
                    successes: successes + 1,
                }
            }
        }
        CircuitState::HalfOpen { .. } => {
            let backoff = compute_backoff_ms(2, 5000, 120000);
            CircuitState::Open {
                retry_after_ms: now_ms + backoff,
                open_count: 2,
            }
        }
        CircuitState::Open { retry_after_ms, open_count } if now_ms >= retry_after_ms => {
            CircuitState::HalfOpen {
                probes_in_flight: 1,
                successes: 0,
            }
        }
        CircuitState::Open { retry_after_ms, open_count } => CircuitState::Open {
            retry_after_ms,
            open_count,
        },
    }
}

pub async fn admit_request(
    tenant: String,
    cost: i64,
    state: CircuitState,
    config: BucketConfig,
    tokens: Option<i64>,
    now_ms: i64,
) -> Result<Decision, LimiterError> {
    guard_positive!(cost, "request cost must be positive");
    guard_positive!(config.capacity);

    if cost > config.max_burst_cost {
        return Err(LimiterError::BurstLimitExceeded {
            cost,
            max_burst: config.max_burst_cost,
        });
    }

    match state {
        CircuitState::Open { retry_after_ms, .. } if now_ms < retry_after_ms => {
            return Err(LimiterError::CircuitOpen { retry_after_ms });
        }
        CircuitState::HalfOpen { probes_in_flight, .. }
            if probes_in_flight >= config.max_half_open_probes =>
        {
            return Err(LimiterError::ProbeLimitReached {
                max_probes: config.max_half_open_probes,
            });
        }
        _ => {}
    }

    let available = tokens.ok_or_else(|| LimiterError::UnknownTenant(tenant.clone()))?;
    if available < cost {
        return Err(LimiterError::QuotaExceeded {
            tenant,
            remaining: available,
        });
    }

    let remaining = available - cost;
    let backoff_ms = if remaining < config.capacity / 10 {
        250
    } else {
        0
    };
    Ok(Decision {
        allowed: true,
        remaining,
        backoff_ms,
    })
}
