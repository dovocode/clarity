export interface WebhookEvent {
    id: string;
    topic: string;
    endpointUrl: string;
    payload: string;
    attempt: number;
}

export interface RetryPolicy {
    maxAttempts: number;
    baseDelayMs: number;
    maxDelayMs: number;
}

export type DeliveryOutcome =
    | { kind: "delivered"; statusCode: number }
    | { kind: "retryable"; statusCode: number; delayMs: number }
    | { kind: "dropped"; reason: string };

export function computeRetryDelay(attempt: number, policy: RetryPolicy): number {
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
    if (event.attempt >= policy.maxAttempts) {
        return { kind: "dropped", reason: `Max attempts (${policy.maxAttempts}) exhausted` };
    }
    const delayMs = computeRetryDelay(event.attempt, policy);
    return { kind: "retryable", statusCode, delayMs };
}

export async function* dispatchBatch(
    events: WebhookEvent[],
    policy: RetryPolicy,
    sendEvent: (event: WebhookEvent) => Promise<number>,
): AsyncGenerator<string> {
    for (const event of events) {
        const statusCode = await sendEvent(event);
        const outcome = classifyResponse(statusCode, event, policy);
        switch (outcome.kind) {
            case "delivered":
                yield `delivered:${event.id}:${statusCode}`;
                break;
            case "retryable":
                yield `retry:${event.id}`;
                break;
            default:
                yield `dropped:${event.id}`;
                break;
        }
    }
}

@Controller("/webhooks")
export class WebhookController {
    constructor(private readonly policy: RetryPolicy) {}

    @Post("/preview")
    async previewDelay(attempt: number): Promise<number> {
        return computeRetryDelay(attempt, this.policy);
    }
}
