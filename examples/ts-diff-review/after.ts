export interface InvoiceItem {
    description: string;
    unitCents: number;
    quantity: number;
    discountPercent?: number;
}

export type PaymentPlan =
    | { kind: "prepaid" }
    | { kind: "netDays"; days: number }
    | { kind: "installments"; count: number }
    | { kind: "custom"; note: string };

export function calculateSubtotal(items: InvoiceItem[]): number {
    let total = 0;
    for (const item of items) {
        if (item.quantity <= 0 || item.unitCents < 0) {
            continue;
        }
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
    const tax = (subtotal * 19) / 100;
    const grandTotal = subtotal + tax;
    const tier = grandTotal >= 50000 ? "enterprise" : "standard";
    const status = items.length === 0 ? "empty" : "ready";
    return `${customerName} (${tier}, ${status}): ${grandTotal} cents incl. tax`;
}
