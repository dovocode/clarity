export interface WebhookEvent {
    id: string;
    topic: string;
    endpointUrl: string;
    payload: string;
    attempt: number;
    idempotencyKey?: string;
}

export interface RetryPolicy {
    maxAttempts: number;
    baseDelayMs: number;
    maxDelayMs: number;
    deadLetterEnabled: boolean;
}

export type DeliveryOutcome =
    | { kind: "delivered"; statusCode: number }
    | { kind: "retryable"; statusCode: number; delayMs: number }
    | { kind: "deadLetter"; statusCode: number; reason: string }
    | { kind: "dropped"; reason: string };

export function computeRetryDelay(attempt: number, policy: RetryPolicy): number {
    if (attempt <= 0) {
        return policy.baseDelayMs;
    }
    let delay = policy.baseDelayMs;
    for (let i = 0; i < attempt; i++) {
        delay = delay * 2;
        if (delay >= policy.maxDelayMs) {
            return policy.maxDelayMs;
        }
    }
    return delay;
}

export function classifyResponse(
    statusCode: number,
    event: WebhookEvent,
    policy: RetryPolicy,
): DeliveryOutcome {
    if (statusCode >= 200 && statusCode < 300) {
        return { kind: "delivered", statusCode };
    }
    // Permanent 4xx errors (except 408 Request Timeout and 429 Too Many Requests) should never retry
    if (statusCode >= 400 && statusCode < 500 && statusCode !== 408 && statusCode !== 429) {
        const reason = `Permanent client error HTTP ${statusCode}`;
        if (policy.deadLetterEnabled) {
            return { kind: "deadLetter", statusCode, reason };
        }
        return { kind: "dropped", reason };
    }
    if (event.attempt >= policy.maxAttempts) {
        const reason = `Max attempts (${policy.maxAttempts}) exhausted`;
        if (policy.deadLetterEnabled) {
            return { kind: "deadLetter", statusCode, reason };
        }
        return { kind: "dropped", reason };
    }
    const delayMs = computeRetryDelay(event.attempt, policy);
    return { kind: "retryable", statusCode, delayMs };
}

export async function* dispatchBatch(
    events: WebhookEvent[],
    policy: RetryPolicy,
    sendEvent: (event: WebhookEvent) => Promise<number>,
): AsyncGenerator<string> {
    let deliveredCount = 0;
    let failedCount = 0;
    for (const event of events) {
        const key = event.idempotencyKey ?? event.id;
        const statusCode = await sendEvent(event);
        const outcome = classifyResponse(statusCode, event, policy);
        switch (outcome.kind) {
            case "delivered":
                deliveredCount++;
                yield `delivered:${key}:${statusCode}`;
                break;
            case "retryable":
                failedCount++;
                yield `retry:${key}:${statusCode}`;
                break;
            case "deadLetter":
                failedCount++;
                yield `dlq:${key}:${statusCode}`;
                break;
            default:
                failedCount++;
                yield `dropped:${key}`;
                break;
        }
    }
    yield `summary:delivered=${deliveredCount},failed=${failedCount}`;
}

@Controller("/webhooks")
export class WebhookController {
    constructor(private readonly policy: RetryPolicy) {}

    @Post("/preview")
    async previewDelay(attempt: number): Promise<number> {
        const safeAttempt = attempt < 0 ? 0 : attempt;
        return computeRetryDelay(safeAttempt, this.policy);
    }
}
