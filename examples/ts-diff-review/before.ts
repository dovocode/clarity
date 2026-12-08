export interface InvoiceItem {
    description: string;
    unitCents: number;
    quantity: number;
}

export type PaymentPlan =
    | { kind: "prepaid" }
    | { kind: "netDays"; days: number }
    | { kind: "installments"; count: number };

export function calculateSubtotal(items: InvoiceItem[]): number {
    let total = 0;
    for (const item of items) {
        total += item.unitCents * item.quantity;
    }
    return total;
}

export function formatInvoiceSummary(
    customerName: string,
    items: InvoiceItem[],
    plan: PaymentPlan,
): string {
    const subtotal = calculateSubtotal(items);
    const tier = subtotal >= 50000 ? "enterprise" : "standard";
    const status = items.length === 0 ? "empty" : "ready";
    return `${customerName} (${tier}, ${status}): ${subtotal} cents`;
}
