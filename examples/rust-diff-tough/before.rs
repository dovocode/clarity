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
    Open { retry_after_ms: i64 },
}

#[derive(Debug, Clone)]
pub enum LimiterError {
    InvalidConfig(String),
    CircuitOpen { retry_after_ms: i64 },
    QuotaExceeded { tenant: String, remaining: i64 },
    UnknownTenant(String),
}

#[derive(Debug, Clone)]
pub struct BucketConfig {
    pub capacity: i64,
    pub refill_per_sec: i64,
    pub failure_threshold: i64,
}

#[derive(Debug, Clone)]
pub struct Decision {
    pub allowed: bool,
    pub remaining: i64,
    pub backoff_ms: i64,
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
            CircuitState::Open {
                retry_after_ms: now_ms + 30000,
            }
        }
        CircuitState::Closed { failures } => CircuitState::Closed {
            failures: failures + 1,
        },
        CircuitState::HalfOpen { probes_in_flight, successes } if succeeded => {
            if successes + 1 >= 2 {
                CircuitState::Closed { failures: 0 }
            } else {
                CircuitState::HalfOpen {
                    probes_in_flight: probes_in_flight - 1,
                    successes: successes + 1,
                }
            }
        }
        CircuitState::HalfOpen { .. } => CircuitState::Open {
            retry_after_ms: now_ms + 30000,
        },
        CircuitState::Open { retry_after_ms } if now_ms >= retry_after_ms => {
            CircuitState::HalfOpen {
                probes_in_flight: 1,
                successes: 0,
            }
        }
        CircuitState::Open { retry_after_ms } => CircuitState::Open { retry_after_ms },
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

    if matches!(state, CircuitState::Open { .. }) {
        match state {
            CircuitState::Open { retry_after_ms } if now_ms < retry_after_ms => {
                return Err(LimiterError::CircuitOpen { retry_after_ms });
            }
            _ => {}
        }
    }

    let available = tokens.ok_or_else(|| LimiterError::UnknownTenant(tenant.clone()))?;
    if available < cost {
        return Err(LimiterError::QuotaExceeded {
            tenant,
            remaining: available,
        });
    }

    let remaining = available - cost;
    Ok(Decision {
        allowed: true,
        remaining,
        backoff_ms: 0,
    })
}
