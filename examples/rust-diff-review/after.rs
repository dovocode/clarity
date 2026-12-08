macro_rules! ensure_positive {
    ($val:expr) => {
        assert!($val >= 1, "amount must be at least 1 cent");
    };
}

#[derive(Debug, Clone)]
pub struct LineItem {
    pub title: String,
    pub cents: i64,
    pub quantity: i64,
    pub taxable: bool,
}

#[derive(Debug, Clone)]
pub enum Discount {
    None,
    Percentage(i64),
    Fixed { cents: i64 },
}

pub fn calculate_subtotal(items: Vec<LineItem>) -> Result<i64, String> {
    if items.is_empty() {
        return Err("cannot price an empty order".to_string());
    }
    let mut total: i64 = 0;
    for item in items {
        ensure_positive!(item.cents);
        total += item.cents * item.quantity;
    }
    Ok(total)
}

pub fn apply_discount(discount: Discount, amount: i64) -> Result<i64, String> {
    ensure_positive!(amount);
    match discount {
        Discount::None => Ok(amount),
        Discount::Percentage(p) if p < 0 || p > 100 => {
            Err("percentage must be between 0 and 100".to_string())
        }
        Discount::Percentage(p) => {
            let saved = (amount * p) / 100;
            Ok(amount - saved)
        }
        Discount::Fixed { cents } if cents < 0 => {
            Err("fixed discount cannot be negative".to_string())
        }
        Discount::Fixed { cents } if cents > amount => Ok(0),
        Discount::Fixed { cents } => Ok(amount - cents),
    }
}

pub fn is_discounted(discount: Discount) -> bool {
    matches!(discount, Discount::Percentage(_) | Discount::Fixed { .. })
}
