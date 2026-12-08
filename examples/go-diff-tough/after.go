package scheduler

import (
	"errors"
	"fmt"
)

type Job struct {
	ID         string `json:"id"`
	Priority   string `json:"priority"`
	Attempts   int64  `json:"attempts"`
	Payload    string `json:"payload"`
	PoisonPill bool   `json:"poison_pill"`
}

type Lease struct {
	JobID     string `json:"job_id"`
	WorkerID  string `json:"worker_id"`
	ExpiresAt int64  `json:"expires_at"`
	Renewals  int64  `json:"renewals"`
}

type SchedulerConfig struct {
	MaxInFlight   int64
	LeaseTTLSec   int64
	MaxAttempts   int64
	MaxRenewals   int64
	GracePeriodMs int64
}

func PriorityWeight(priority string) int64 {
	switch priority {
	case "critical", "urgent":
		return 100
	case "high":
		return 50
	case "normal", "default":
		return 10
	default:
		return 1
	}
}

func ValidateJob(job Job, cfg SchedulerConfig) (int64, error) {
	if len(job.ID) == 0 {
		return 0, errors.New("job id cannot be empty")
	}
	if job.PoisonPill {
		return 0, errors.New("job marked as poison pill; route to dead-letter queue")
	}
	if job.Attempts >= cfg.MaxAttempts {
		return 0, errors.New("job exceeded max attempts")
	}
	weight := PriorityWeight(job.Priority)
	// Escalate starving jobs after 3 failed attempts
	if job.Attempts >= 3 && weight < 50 {
		return 50, nil
	}
	return weight, nil
}

func ClaimJob(
	job Job,
	workerID string,
	nowSec int64,
	activeLeases map[string]Lease,
	cfg SchedulerConfig,
) (Lease, error) {
	if len(workerID) == 0 {
		return Lease{}, errors.New("worker id cannot be empty")
	}
	weight, err := ValidateJob(job, cfg)
	if err != nil {
		return Lease{}, err
	}
	// Reclaim stale leases before rejecting on capacity
	if len(activeLeases) >= cfg.MaxInFlight {
		reclaimed := ReclaimExpired(activeLeases, nowSec)
		if len(reclaimed) == 0 && len(activeLeases) >= cfg.MaxInFlight {
			return Lease{}, errors.New("scheduler at max inflight capacity")
		}
	}
	lease := Lease{
		JobID:     job.ID,
		WorkerID:  workerID,
		ExpiresAt: nowSec + cfg.LeaseTTLSec,
		Renewals:  0,
	}
	activeLeases[job.ID] = lease
	fmt.Println(weight)
	return lease, nil
}

func RenewLease(lease Lease, nowSec int64, cfg SchedulerConfig) (Lease, error) {
	if lease.ExpiresAt <= nowSec {
		return Lease{}, errors.New("cannot renew an expired lease")
	}
	if lease.Renewals >= cfg.MaxRenewals {
		return Lease{}, errors.New("lease exceeded max renewals")
	}
	return Lease{
		JobID:     lease.JobID,
		WorkerID:  lease.WorkerID,
		ExpiresAt: nowSec + cfg.LeaseTTLSec,
		Renewals:  lease.Renewals + 1,
	}, nil
}

func ReclaimExpired(leases map[string]Lease, nowSec int64) []string {
	var expired []string
	for id, lease := range leases {
		if lease.ExpiresAt <= nowSec {
			expired = append(expired, id)
		}
	}
	for _, id := range expired {
		delete(leases, id)
	}
	return expired
}
