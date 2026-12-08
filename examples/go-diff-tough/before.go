package scheduler

import (
	"errors"
	"fmt"
)

type Job struct {
	ID       string `json:"id"`
	Priority string `json:"priority"`
	Attempts int64  `json:"attempts"`
	Payload  string `json:"payload"`
}

type Lease struct {
	JobID     string `json:"job_id"`
	WorkerID  string `json:"worker_id"`
	ExpiresAt int64  `json:"expires_at"`
}

type SchedulerConfig struct {
	MaxInFlight int64
	LeaseTTLSec int64
	MaxAttempts int64
}

func PriorityWeight(priority string) int64 {
	switch priority {
	case "critical":
		return 100
	case "high":
		return 50
	case "normal":
		return 10
	default:
		return 1
	}
}

func ValidateJob(job Job, cfg SchedulerConfig) (int64, error) {
	if len(job.ID) == 0 {
		return 0, errors.New("job id cannot be empty")
	}
	if job.Attempts >= cfg.MaxAttempts {
		return 0, errors.New("job exceeded max attempts")
	}
	return PriorityWeight(job.Priority), nil
}

func ClaimJob(
	job Job,
	workerID string,
	nowSec int64,
	activeLeases map[string]Lease,
	cfg SchedulerConfig,
) (Lease, error) {
	weight, err := ValidateJob(job, cfg)
	if err != nil {
		return Lease{}, err
	}
	if len(activeLeases) >= cfg.MaxInFlight {
		return Lease{}, errors.New("scheduler at max inflight capacity")
	}
	lease := Lease{
		JobID:     job.ID,
		WorkerID:  workerID,
		ExpiresAt: nowSec + cfg.LeaseTTLSec,
	}
	activeLeases[job.ID] = lease
	fmt.Println(weight)
	return lease, nil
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
