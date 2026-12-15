use super::{DiffHunk, DiffLine, FileDiffReview};

pub(super) enum Evidence {
    Comparison(String),
    Translation,
    Source(&'static str),
}

pub(super) fn evidence(d: &FileDiffReview) -> Evidence {
    if d.original_hunks.is_empty() {
        return Evidence::Translation;
    }
    let touches_nullable = |line: &DiffLine| match line {
        DiffLine::Added(s) | DiffLine::Removed(s) => s
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|w| matches!(w, "null" | "undefined")),
        DiffLine::Context(_) | DiffLine::Note(_) => false,
    };
    if d.language == super::DiffLanguage::Translated(super::SourceLanguage::TypeScript)
        && d.original_hunks
            .iter()
            .flat_map(|h| &h.lines)
            .any(touches_nullable)
    {
        return Evidence::Source("Clarity can display both null and undefined as none.");
    }
    if d.full_hunks.is_empty() {
        return Evidence::Source("The translation shows no difference.");
    }
    if !d.warnings.is_empty() {
        return Evidence::Source("The translator reported unsupported code.");
    }
    if d.original_hunks.len() > d.full_hunks.len() && d.moved_lines == 0 {
        return Evidence::Source("Some source changes may be missing from the translation.");
    }
    if let Some(example) = comparison(&d.original_hunks) {
        return Evidence::Comparison(example);
    }
    Evidence::Translation
}

// Only explain the comparison itself. A surrounding negation, guard or early
// return can reverse its effect on the function.
fn comparison(hunks: &[DiffHunk]) -> Option<String> {
    let [hunk] = hunks else { return None };
    let mut changes = hunk
        .lines
        .iter()
        .filter(|l| !matches!(l, DiffLine::Context(_)));
    let (Some(DiffLine::Removed(old)), Some(DiffLine::Added(new)), None) =
        (changes.next(), changes.next(), changes.next())
    else {
        return None;
    };
    let parse = |s: &str| {
        if s.contains(['"', '\'', '`']) || s.contains("//") || s.contains("/*") {
            return None;
        }
        let normalized = s
            .replace(" is above ", " > ")
            .replace(" is at least ", " >= ")
            .replace(" is below ", " < ")
            .replace(" is at most ", " <= ");
        let s = normalized.as_str();
        let pos = s
            .char_indices()
            .find(|(i, c)| matches!(c, '<' | '>') && !s[..*i].ends_with(['=', '-']))?
            .0;
        let prefix = &s[..pos];
        let field = prefix
            .trim_end()
            .rsplit(|c: char| !c.is_alphanumeric() && c != '_' && c != '.')
            .next()?;
        let before = prefix.trim_end().strip_suffix(field)?.trim_end();
        if field.is_empty()
            || !field.starts_with(|c: char| c.is_alphabetic() || c == '_')
            || !(before.is_empty()
                || before.ends_with(['(', '{'])
                || ["return", "if", "require", "where", "&&", "||", "=>"]
                    .iter()
                    .any(|token| before.ends_with(token)))
        {
            return None;
        }
        let op = &s[pos..pos + 1 + usize::from(s[pos + 1..].starts_with('='))];
        let rest = s[pos + op.len()..].trim_start();
        let digits = rest
            .trim_start_matches('-')
            .chars()
            .take_while(char::is_ascii_digit)
            .count()
            + usize::from(rest.starts_with('-'));
        let number = rest[..digits].parse::<i64>().ok()?;
        if number.to_string() != rest[..digits] {
            return None;
        }
        let tail = &rest[digits..];
        if !tail.trim_start().starts_with("otherwise ")
            && !tail.trim_start().starts_with([';', ')', ',', '{', '}'])
            && !tail.trim().is_empty()
        {
            return None;
        }
        Some((
            prefix.to_owned(),
            field.to_owned(),
            op.to_owned(),
            number,
            tail.to_owned(),
        ))
    };
    let (p, field, op, n, t) = parse(old)?;
    let (p2, _, op2, n2, t2) = parse(new)?;
    if p != p2
        || t != t2
        || (op == op2 && n == n2)
        || n.unsigned_abs().max(n2.unsigned_abs()) >= 1 << 53
    {
        return None;
    }
    let test = |x, op: &str, n| match op {
        "<" => x < n,
        "<=" => x <= n,
        ">" => x > n,
        _ => x >= n,
    };
    let mut points = vec![n - 1, n, n + 1, n2 - 1, n2, n2 + 1];
    points.sort_unstable();
    points.dedup();
    let examples = points
        .into_iter()
        .map(|x| format!("{x} ({} → {})", test(x, &op, n), test(x, &op2, n2)))
        .collect::<Vec<_>>()
        .join(", ");
    let phrase = |op: &str| match op {
        ">" => "above",
        ">=" => "at least",
        "<" => "below",
        _ => "at most",
    };
    Some(format!(
        "- {field} is {} {n}\n+ {field} is {} {n2}\n  Before → after for {field} = {examples}",
        phrase(&op),
        phrase(&op2)
    ))
}

pub(super) fn rule_summary(hunks: &[DiffHunk]) -> Vec<String> {
    let mut changes = vec![];
    for hunk in hunks {
        let removed = hunk.lines.iter().filter_map(|line| match line {
            DiffLine::Removed(s) => Some(s.trim()),
            _ => None,
        });
        let added = hunk.lines.iter().filter_map(|line| match line {
            DiffLine::Added(s) => Some(s.trim()),
            _ => None,
        });
        for (old, new) in removed.zip(added) {
            if let Some(example) = rule_change(old, new) {
                changes.push(example);
            }
        }
    }
    changes
}

fn rule_change(old: &str, new: &str) -> Option<String> {
    let a: Vec<_> = old.split_whitespace().collect();
    let b: Vec<_> = new.split_whitespace().collect();
    if a.len() != b.len() || old.contains(['"', '/']) || new.contains(['"', '/']) {
        return None;
    }
    let mut edits = a.iter().zip(&b).enumerate().filter(|(_, (x, y))| x != y);
    let (i, (x, y)) = edits.next()?;
    if edits.next().is_some() {
        return None;
    }
    let (from, to) = (x.parse::<u32>().ok()?, y.parse::<u32>().ok()?);
    match (&a[..i], &a[i + 1..]) {
        (["take"], []) => Some(format!("Row limit changed from {from} to {to}.")),
        (["retry", "up", "to"], ["times"]) => Some(format!(
            "The call can retry {to} times. The previous limit was {from}."
        )),
        (["run", "up", "to"], ["at", "once"]) => {
            Some(format!("Concurrency changed from {from} to {to} calls."))
        }
        ([.., op @ ("plus" | "minus")], ["percent", "rounded", "to", "nearest"]) => {
            let example = |n: u32| {
                if *op == "plus" {
                    1000 + 10 * i64::from(n)
                } else {
                    1000 - 10 * i64::from(n)
                }
            };
            Some(format!(
                "For an input of 1000, {op} {from} percent gives {} and {op} {to} percent gives {}.",
                example(from),
                example(to)
            ))
        }
        _ => None,
    }
}
