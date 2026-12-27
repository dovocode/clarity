//! Zero-dependency embedded SQL relational database engine (`clarity:sql`).
//! Supports in-memory and file-backed databases with CRC-32 checksummed ACID WAL,
//! B-Tree secondary indexes (`CREATE [UNIQUE] INDEX` / `DROP INDEX`), `EXPLAIN`,
//! CREATE/DROP TABLE, INSERT, SELECT (WHERE, LIKE, INNER/LEFT JOIN, GROUP BY,
//! aggregates, ORDER BY, LIMIT/OFFSET), UPDATE, DELETE, positional `?` parameter
//! binding, and BEGIN/COMMIT/ROLLBACK.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::OpenOptions;
use std::io::Write;
use std::ops::Bound;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicI64, Ordering as AtomicOrdering};
use std::sync::{Mutex, OnceLock};

use crate::lsp::json::{JsonValue, parse_json};
use crate::std_pkgs::crc32;
use crate::std_pkgs::json::format_json;

static NEXT_DB_ID: AtomicI64 = AtomicI64::new(1);
static DBS: OnceLock<Mutex<BTreeMap<i64, SqlDb>>> = OnceLock::new();

fn db_registry() -> &'static Mutex<BTreeMap<i64, SqlDb>> {
    DBS.get_or_init(|| Mutex::new(BTreeMap::new()))
}

#[derive(Debug, Clone, PartialEq)]
pub enum SqlVal {
    Null,
    Int(i64),
    Float(f64),
    Text(String),
    Bool(bool),
}

impl SqlVal {
    fn to_json(&self) -> JsonValue {
        match self {
            SqlVal::Null => JsonValue::Null,
            SqlVal::Int(n) => JsonValue::Int(*n),
            SqlVal::Float(f) => JsonValue::Float(*f),
            SqlVal::Text(s) => JsonValue::String(s.clone()),
            SqlVal::Bool(b) => JsonValue::Bool(*b),
        }
    }

    fn from_json(v: &JsonValue) -> Self {
        match v {
            JsonValue::Null => SqlVal::Null,
            JsonValue::Bool(b) => SqlVal::Bool(*b),
            JsonValue::Int(n) => SqlVal::Int(*n),
            JsonValue::Float(n) => {
                if n.fract() == 0.0 && *n >= i64::MIN as f64 && *n <= i64::MAX as f64 {
                    SqlVal::Int(*n as i64)
                } else {
                    SqlVal::Float(*n)
                }
            }
            JsonValue::String(s) => SqlVal::Text(s.clone()),
            other => SqlVal::Text(format_json(other)),
        }
    }

    fn from_param(raw: &str) -> Self {
        if raw == "NULL" || raw == "null" {
            return SqlVal::Null;
        }
        if raw == "true" {
            return SqlVal::Bool(true);
        }
        if raw == "false" {
            return SqlVal::Bool(false);
        }
        if let Ok(i) = raw.parse::<i64>() {
            return SqlVal::Int(i);
        }
        if let Ok(f) = raw.parse::<f64>()
            && raw.contains('.')
        {
            return SqlVal::Float(f);
        }
        SqlVal::Text(raw.to_string())
    }

    fn as_f64(&self) -> Option<f64> {
        match self {
            SqlVal::Int(n) => Some(*n as f64),
            SqlVal::Float(f) => Some(*f),
            SqlVal::Bool(b) => Some(if *b { 1.0 } else { 0.0 }),
            SqlVal::Text(s) => s.parse::<f64>().ok(),
            SqlVal::Null => None,
        }
    }

    fn as_text(&self) -> String {
        match self {
            SqlVal::Null => String::new(),
            SqlVal::Int(n) => n.to_string(),
            SqlVal::Float(f) => {
                if f.fract() == 0.0 {
                    format!("{:.1}", f)
                } else {
                    f.to_string()
                }
            }
            SqlVal::Text(s) => s.clone(),
            SqlVal::Bool(b) => b.to_string(),
        }
    }

    fn is_truthy(&self) -> bool {
        match self {
            SqlVal::Null => false,
            SqlVal::Bool(b) => *b,
            SqlVal::Int(n) => *n != 0,
            SqlVal::Float(f) => *f != 0.0,
            SqlVal::Text(s) => !s.is_empty(),
        }
    }

    fn cmp_val(&self, other: &Self) -> Ordering {
        match (self, other) {
            (SqlVal::Null, SqlVal::Null) => Ordering::Equal,
            (SqlVal::Null, _) => Ordering::Less,
            (_, SqlVal::Null) => Ordering::Greater,
            (SqlVal::Int(a), SqlVal::Int(b)) => a.cmp(b),
            (SqlVal::Int(a), SqlVal::Float(b)) => (*a as f64)
                .partial_cmp(b)
                .unwrap_or(Ordering::Equal),
            (SqlVal::Float(a), SqlVal::Int(b)) => a
                .partial_cmp(&(*b as f64))
                .unwrap_or(Ordering::Equal),
            (SqlVal::Float(a), SqlVal::Float(b)) => a.partial_cmp(b).unwrap_or(Ordering::Equal),
            (SqlVal::Bool(a), SqlVal::Bool(b)) => a.cmp(b),
            (SqlVal::Text(a), SqlVal::Text(b)) => a.cmp(b),
            (a, b) => a.as_text().cmp(&b.as_text()),
        }
    }
}

#[derive(Debug, Clone)]
struct IndexKey(SqlVal);

impl IndexKey {
    fn type_rank(&self) -> u8 {
        match &self.0 {
            SqlVal::Null => 0,
            SqlVal::Bool(_) => 1,
            SqlVal::Int(_) | SqlVal::Float(_) => 2,
            SqlVal::Text(_) => 3,
        }
    }
}

impl PartialEq for IndexKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for IndexKey {}

impl PartialOrd for IndexKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IndexKey {
    fn cmp(&self, other: &Self) -> Ordering {
        let ra = self.type_rank();
        let rb = other.type_rank();
        if ra != rb {
            return ra.cmp(&rb);
        }
        match (&self.0, &other.0) {
            (SqlVal::Null, SqlVal::Null) => Ordering::Equal,
            (SqlVal::Bool(a), SqlVal::Bool(b)) => a.cmp(b),
            (SqlVal::Int(a), SqlVal::Int(b)) => a.cmp(b),
            (SqlVal::Int(a), SqlVal::Float(b)) => (*a as f64).total_cmp(b),
            (SqlVal::Float(a), SqlVal::Int(b)) => a.total_cmp(&(*b as f64)),
            (SqlVal::Float(a), SqlVal::Float(b)) => a.total_cmp(b),
            (SqlVal::Text(a), SqlVal::Text(b)) => a.cmp(b),
            _ => Ordering::Equal,
        }
    }
}

#[derive(Debug, Clone)]
struct IndexDef {
    name: String,
    table: String,
    column: String,
    col_idx: usize,
    unique: bool,
    tree: BTreeMap<IndexKey, Vec<usize>>,
}

impl IndexDef {
    fn rebuild(&mut self, table: &Table) -> Result<(), String> {
        self.tree.clear();
        for (row_idx, row) in table.rows.iter().enumerate() {
            let val = row.get(self.col_idx).cloned().unwrap_or(SqlVal::Null);
            let key = IndexKey(val);
            if self.unique && !matches!(key.0, SqlVal::Null) && self.tree.contains_key(&key) {
                return Err(format!(
                    "UNIQUE index '{}' constraint failed on {}.{}",
                    self.name, self.table, self.column
                ));
            }
            self.tree.entry(key).or_default().push(row_idx);
        }
        Ok(())
    }
}

#[derive(Debug, Clone)]
struct ColumnDef {
    name: String,
    primary_key: bool,
    auto_increment: bool,
    default_val: Option<SqlVal>,
}

#[derive(Debug, Clone)]
struct Table {
    name: String,
    columns: Vec<ColumnDef>,
    rows: Vec<Vec<SqlVal>>,
    next_id: i64,
}

#[derive(Debug, Clone)]
struct TxBackup {
    tables: BTreeMap<String, Table>,
    indexes: BTreeMap<String, IndexDef>,
}

#[derive(Debug, Clone)]
struct SqlDb {
    tables: BTreeMap<String, Table>,
    indexes: BTreeMap<String, IndexDef>,
    tx_backup: Option<TxBackup>,
    tx_wal_ops: Vec<(String, Vec<String>)>,
    file_path: Option<PathBuf>,
}

fn wal_path(db_path: &Path) -> PathBuf {
    let mut os = db_path.as_os_str().to_os_string();
    os.push(".wal");
    PathBuf::from(os)
}

impl SqlDb {
    fn new(file_path: Option<PathBuf>) -> Self {
        Self {
            tables: BTreeMap::new(),
            indexes: BTreeMap::new(),
            tx_backup: None,
            tx_wal_ops: Vec::new(),
            file_path,
        }
    }

    fn rebuild_indexes_for_table(&mut self, table_key: &str) -> Result<(), String> {
        let Some(tbl) = self.tables.get(table_key) else {
            return Ok(());
        };
        let matching: Vec<String> = self
            .indexes
            .iter()
            .filter(|(_, idx)| idx.table.eq_ignore_ascii_case(table_key))
            .map(|(k, _)| k.clone())
            .collect();
        for idx_key in matching {
            if let Some(idx) = self.indexes.get_mut(&idx_key) {
                idx.rebuild(tbl)?;
            }
        }
        Ok(())
    }

    fn append_wal_tx(&self, ops: &[(String, Vec<String>)]) -> Result<(), String> {
        if ops.is_empty() {
            return Ok(());
        }
        let Some(path) = &self.file_path else {
            return Ok(());
        };
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create db directory: {e}"))?;
        }
        let arr: Vec<JsonValue> = ops
            .iter()
            .map(|(sql, params)| {
                JsonValue::Object(vec![
                    ("sql".to_string(), JsonValue::String(sql.clone())),
                    (
                        "params".to_string(),
                        JsonValue::Array(
                            params
                                .iter()
                                .map(|p| JsonValue::String(p.clone()))
                                .collect(),
                        ),
                    ),
                ])
            })
            .collect();
        let payload = format_json(&JsonValue::Object(vec![(
            "tx".to_string(),
            JsonValue::Array(arr),
        )]));
        let checksum = crc32(payload.as_bytes());
        let line = format!("WAL1 {:08x} {} {}\n", checksum, payload.len(), payload);
        let wp = wal_path(path);
        let mut f = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&wp)
            .map_err(|e| format!("failed to open WAL file: {e}"))?;
        f.write_all(line.as_bytes())
            .map_err(|e| format!("failed to append WAL record: {e}"))?;
        f.sync_data()
            .map_err(|e| format!("failed to sync WAL record: {e}"))
    }

    fn checkpoint_to_disk(&self) -> Result<(), String> {
        if self.tx_backup.is_some() {
            return Ok(());
        }
        let Some(path) = &self.file_path else {
            return Ok(());
        };
        let mut root = Vec::new();
        for (name, tbl) in &self.tables {
            let cols = tbl
                .columns
                .iter()
                .map(|c| {
                    JsonValue::Object(vec![
                        ("name".to_string(), JsonValue::String(c.name.clone())),
                        ("pk".to_string(), JsonValue::Bool(c.primary_key)),
                        ("ai".to_string(), JsonValue::Bool(c.auto_increment)),
                    ])
                })
                .collect();
            let rows = tbl
                .rows
                .iter()
                .map(|r| JsonValue::Array(r.iter().map(SqlVal::to_json).collect()))
                .collect();
            let idxs: Vec<JsonValue> = self
                .indexes
                .values()
                .filter(|idx| idx.table.eq_ignore_ascii_case(name))
                .map(|idx| {
                    JsonValue::Object(vec![
                        ("name".to_string(), JsonValue::String(idx.name.clone())),
                        ("column".to_string(), JsonValue::String(idx.column.clone())),
                        ("unique".to_string(), JsonValue::Bool(idx.unique)),
                    ])
                })
                .collect();
            let mut tmap = vec![
                ("columns".to_string(), JsonValue::Array(cols)),
                ("nextId".to_string(), JsonValue::Int(tbl.next_id)),
                ("rows".to_string(), JsonValue::Array(rows)),
            ];
            if !idxs.is_empty() {
                tmap.push(("indexes".to_string(), JsonValue::Array(idxs)));
            }
            root.push((name.clone(), JsonValue::Object(tmap)));
        }
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create db directory: {e}"))?;
        }
        let content = format_json(&JsonValue::Object(root));
        let mut tmp_os = path.as_os_str().to_os_string();
        tmp_os.push(".tmp");
        let tmp_path = PathBuf::from(tmp_os);
        {
            let mut f = OpenOptions::new()
                .create(true)
                .write(true)
                .truncate(true)
                .open(&tmp_path)
                .map_err(|e| format!("failed to create sql checkpoint temp file: {e}"))?;
            f.write_all(content.as_bytes())
                .map_err(|e| format!("failed to write sql checkpoint file: {e}"))?;
            f.sync_data()
                .map_err(|e| format!("failed to sync sql checkpoint file: {e}"))?;
        }
        std::fs::rename(&tmp_path, path)
            .map_err(|e| format!("failed to atomically replace sql db file: {e}"))?;
        let wp = wal_path(path);
        if wp.exists() {
            let _ = std::fs::remove_file(&wp);
        }
        Ok(())
    }

    fn replay_wal(&mut self) -> Result<(), String> {
        let Some(path) = &self.file_path else {
            return Ok(());
        };
        let wp = wal_path(path);
        if !wp.exists() {
            return Ok(());
        }
        let raw = std::fs::read_to_string(&wp)
            .map_err(|e| format!("failed to read sql WAL file: {e}"))?;
        for line in raw.lines() {
            let Some(rest) = line.strip_prefix("WAL1 ") else {
                // Stop safely at a torn/unrecognized trailing frame.
                break;
            };
            let mut parts = rest.splitn(3, ' ');
            let (Some(crc_hex), Some(len_str), Some(payload)) =
                (parts.next(), parts.next(), parts.next())
            else {
                break;
            };
            let Ok(expected_crc) = u32::from_str_radix(crc_hex, 16) else {
                break;
            };
            let Ok(expected_len) = len_str.parse::<usize>() else {
                break;
            };
            if payload.len() != expected_len || crc32(payload.as_bytes()) != expected_crc {
                // Torn or corrupted trailing record: discard safely without losing prior commits.
                break;
            }
            let Ok(JsonValue::Object(fields)) = parse_json(payload) else {
                break;
            };
            let Some((_, JsonValue::Array(ops))) = fields.iter().find(|(k, _)| k == "tx") else {
                break;
            };
            let backup_tables = self.tables.clone();
            let backup_indexes = self.indexes.clone();
            let mut ok = true;
            for op in ops {
                let sql_s = op.get("sql").and_then(|v| v.as_str()).unwrap_or("");
                let params: Vec<String> = match op.get("params") {
                    Some(JsonValue::Array(ps)) => ps
                        .iter()
                        .filter_map(|v| v.as_str().map(|s| s.to_string()))
                        .collect(),
                    _ => Vec::new(),
                };
                if exec_statement_on_db(self, sql_s, &params).is_err() {
                    ok = false;
                    break;
                }
            }
            if !ok {
                self.tables = backup_tables;
                self.indexes = backup_indexes;
                break;
            }
        }
        Ok(())
    }

    fn load_file(path: PathBuf) -> Result<Self, String> {
        let mut db = Self::new(Some(path.clone()));
        if path.exists() {
            let raw = std::fs::read_to_string(&path)
                .map_err(|e| format!("failed to read sql db file: {e}"))?;
            if !raw.trim().is_empty() {
                let val = parse_json(&raw).map_err(|e| format!("corrupt sql db file: {e}"))?;
                let JsonValue::Object(obj) = val else {
                    return Err("corrupt sql db root".to_string());
                };
                for (name, tv) in obj {
                    let mut columns = Vec::new();
                    if let Some(JsonValue::Array(carr)) = tv.get("columns") {
                        for cv in carr {
                            let cname = cv
                                .get("name")
                                .and_then(|v| v.as_str())
                                .unwrap_or("")
                                .to_string();
                            let pk = matches!(cv.get("pk"), Some(JsonValue::Bool(true)));
                            let ai = matches!(cv.get("ai"), Some(JsonValue::Bool(true)));
                            columns.push(ColumnDef {
                                name: cname,
                                primary_key: pk,
                                auto_increment: ai,
                                default_val: None,
                            });
                        }
                    }
                    let next_id = tv.get("nextId").and_then(|v| v.as_i64()).unwrap_or(1);
                    let mut rows = Vec::new();
                    if let Some(JsonValue::Array(rarr)) = tv.get("rows") {
                        for rv in rarr {
                            if let JsonValue::Array(cells) = rv {
                                rows.push(cells.iter().map(SqlVal::from_json).collect());
                            }
                        }
                    }
                    let tbl = Table {
                        name: name.clone(),
                        columns,
                        rows,
                        next_id,
                    };
                    let mut loaded_idxs = Vec::new();
                    if let Some(JsonValue::Array(iarr)) = tv.get("indexes") {
                        for iv in iarr {
                            let iname = iv
                                .get("name")
                                .and_then(|v| v.as_str())
                                .unwrap_or("")
                                .to_string();
                            let icol = iv
                                .get("column")
                                .and_then(|v| v.as_str())
                                .unwrap_or("")
                                .to_string();
                            let iuniq = matches!(iv.get("unique"), Some(JsonValue::Bool(true)));
                            if let Some(col_idx) = tbl
                                .columns
                                .iter()
                                .position(|c| c.name.eq_ignore_ascii_case(&icol))
                            {
                                let mut idx = IndexDef {
                                    name: iname,
                                    table: name.clone(),
                                    column: icol,
                                    col_idx,
                                    unique: iuniq,
                                    tree: BTreeMap::new(),
                                };
                                idx.rebuild(&tbl)?;
                                loaded_idxs.push(idx);
                            }
                        }
                    }
                    db.tables.insert(name.clone(), tbl);
                    for idx in loaded_idxs {
                        db.indexes.insert(idx.name.to_ascii_lowercase(), idx);
                    }
                }
            }
        }
        db.replay_wal()?;
        Ok(db)
    }
}

pub fn open_memory() -> i64 {
    let id = NEXT_DB_ID.fetch_add(1, AtomicOrdering::SeqCst);
    let mut guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    guard.insert(id, SqlDb::new(None));
    id
}

pub fn open_file(path: &str) -> Result<i64, String> {
    let db = SqlDb::load_file(PathBuf::from(path))?;
    let id = NEXT_DB_ID.fetch_add(1, AtomicOrdering::SeqCst);
    let mut guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    guard.insert(id, db);
    Ok(id)
}

pub fn checkpoint(handle: i64) -> Result<bool, String> {
    let guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    let db = guard
        .get(&handle)
        .ok_or_else(|| format!("unknown sql handle {handle}"))?;
    db.checkpoint_to_disk()?;
    Ok(true)
}

pub fn close(handle: i64) -> bool {
    let mut guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(db) = guard.remove(&handle) {
        let _ = db.checkpoint_to_disk();
        true
    } else {
        false
    }
}

pub fn begin(handle: i64) -> Result<(), String> {
    let mut guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    let db = guard
        .get_mut(&handle)
        .ok_or_else(|| format!("unknown sql handle {handle}"))?;
    if db.tx_backup.is_none() {
        db.tx_backup = Some(TxBackup {
            tables: db.tables.clone(),
            indexes: db.indexes.clone(),
        });
        db.tx_wal_ops.clear();
    }
    Ok(())
}

pub fn commit(handle: i64) -> Result<(), String> {
    let mut guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    let db = guard
        .get_mut(&handle)
        .ok_or_else(|| format!("unknown sql handle {handle}"))?;
    let ops = std::mem::take(&mut db.tx_wal_ops);
    db.tx_backup = None;
    db.append_wal_tx(&ops)
}

pub fn rollback(handle: i64) -> Result<(), String> {
    let mut guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    let db = guard
        .get_mut(&handle)
        .ok_or_else(|| format!("unknown sql handle {handle}"))?;
    if let Some(backup) = db.tx_backup.take() {
        db.tables = backup.tables;
        db.indexes = backup.indexes;
    }
    db.tx_wal_ops.clear();
    Ok(())
}

pub fn table_names(handle: i64) -> Result<Vec<String>, String> {
    let guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    let db = guard
        .get(&handle)
        .ok_or_else(|| format!("unknown sql handle {handle}"))?;
    Ok(db.tables.keys().cloned().collect())
}

pub fn exec(handle: i64, sql: &str, params: &[String]) -> Result<i64, String> {
    let mut guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    let db = guard
        .get_mut(&handle)
        .ok_or_else(|| format!("unknown sql handle {handle}"))?;
    let upper = sql.trim_start().to_ascii_uppercase();
    if upper.starts_with("PRAGMA") && upper.contains("WAL_CHECKPOINT") {
        db.checkpoint_to_disk()?;
        return Ok(0);
    }
    let was_in_tx = db.tx_backup.is_some();
    let affected = exec_statement_on_db(db, sql, params)?;
    let now_in_tx = db.tx_backup.is_some();
    if upper.starts_with("BEGIN") || upper.starts_with("ROLLBACK") {
        if upper.starts_with("ROLLBACK") {
            db.tx_wal_ops.clear();
        }
    } else if upper.starts_with("COMMIT") {
        let ops = std::mem::take(&mut db.tx_wal_ops);
        db.append_wal_tx(&ops)?;
    } else if now_in_tx {
        db.tx_wal_ops.push((sql.to_string(), params.to_vec()));
    } else if !was_in_tx {
        db.append_wal_tx(&[(sql.to_string(), params.to_vec())])?;
    }
    Ok(affected)
}

pub fn exec_script(handle: i64, script: &str) -> Result<i64, String> {
    let stmts = split_sql_statements(script);
    let mut total = 0i64;
    for stmt in stmts {
        let trimmed = stmt.trim();
        if trimmed.is_empty() {
            continue;
        }
        total += exec(handle, trimmed, &[])?;
    }
    Ok(total)
}

pub fn query_json(handle: i64, sql: &str, params: &[String]) -> Result<String, String> {
    let guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    let db = guard
        .get(&handle)
        .ok_or_else(|| format!("unknown sql handle {handle}"))?;
    let rows = query_rows_on_db(db, sql, params)?;
    let arr = rows
        .into_iter()
        .map(|row| {
            let obj = row.into_iter().map(|(k, v)| (k, v.to_json())).collect();
            JsonValue::Object(obj)
        })
        .collect();
    Ok(format_json(&JsonValue::Array(arr)))
}

pub fn query_scalar(handle: i64, sql: &str, params: &[String]) -> Result<String, String> {
    let guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
    let db = guard
        .get(&handle)
        .ok_or_else(|| format!("unknown sql handle {handle}"))?;
    let rows = query_rows_on_db(db, sql, params)?;
    if let Some(first) = rows.first()
        && let Some((_, val)) = first.first()
    {
        return Ok(val.as_text());
    }
    Ok(String::new())
}

fn split_sql_statements(script: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_single = false;
    let mut chars = script.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\'' {
            cur.push(c);
            if in_single && chars.peek() == Some(&'\'') {
                cur.push(chars.next().unwrap());
            } else {
                in_single = !in_single;
            }
        } else if c == ';' && !in_single {
            out.push(std::mem::take(&mut cur));
        } else {
            cur.push(c);
        }
    }
    if !cur.trim().is_empty() {
        out.push(cur);
    }
    out
}

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Ident(String),
    Int(i64),
    Float(f64),
    Str(String),
    Param,
    LParen,
    RParen,
    Comma,
    Dot,
    Star,
    Semi,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Slash,
    Concat,
}

fn tokenize(input: &str) -> Result<Vec<Tok>, String> {
    let mut toks = Vec::new();
    let bytes = input.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        match b {
            b'(' => {
                toks.push(Tok::LParen);
                i += 1;
            }
            b')' => {
                toks.push(Tok::RParen);
                i += 1;
            }
            b',' => {
                toks.push(Tok::Comma);
                i += 1;
            }
            b'.' => {
                toks.push(Tok::Dot);
                i += 1;
            }
            b'*' => {
                toks.push(Tok::Star);
                i += 1;
            }
            b';' => {
                toks.push(Tok::Semi);
                i += 1;
            }
            b'?' => {
                toks.push(Tok::Param);
                i += 1;
            }
            b'+' => {
                toks.push(Tok::Plus);
                i += 1;
            }
            b'-' => {
                toks.push(Tok::Minus);
                i += 1;
            }
            b'/' => {
                toks.push(Tok::Slash);
                i += 1;
            }
            b'=' => {
                toks.push(Tok::Eq);
                i += 1;
            }
            b'!' if i + 1 < bytes.len() && bytes[i + 1] == b'=' => {
                toks.push(Tok::Ne);
                i += 2;
            }
            b'<' if i + 1 < bytes.len() && bytes[i + 1] == b'>' => {
                toks.push(Tok::Ne);
                i += 2;
            }
            b'<' if i + 1 < bytes.len() && bytes[i + 1] == b'=' => {
                toks.push(Tok::Le);
                i += 2;
            }
            b'<' => {
                toks.push(Tok::Lt);
                i += 1;
            }
            b'>' if i + 1 < bytes.len() && bytes[i + 1] == b'=' => {
                toks.push(Tok::Ge);
                i += 2;
            }
            b'>' => {
                toks.push(Tok::Gt);
                i += 1;
            }
            b'|' if i + 1 < bytes.len() && bytes[i + 1] == b'|' => {
                toks.push(Tok::Concat);
                i += 2;
            }
            b'\'' => {
                i += 1;
                let mut s = String::new();
                while i < bytes.len() {
                    if bytes[i] == b'\'' {
                        if i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
                            s.push('\'');
                            i += 2;
                        } else {
                            i += 1;
                            break;
                        }
                    } else {
                        let ch = input[i..].chars().next().unwrap();
                        s.push(ch);
                        i += ch.len_utf8();
                    }
                }
                toks.push(Tok::Str(s));
            }
            b'"' | b'`' => {
                let q = b;
                i += 1;
                let start = i;
                while i < bytes.len() && bytes[i] != q {
                    i += 1;
                }
                toks.push(Tok::Ident(input[start..i].to_string()));
                if i < bytes.len() {
                    i += 1;
                }
            }
            b'0'..=b'9' => {
                let start = i;
                let mut is_float = false;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                if i < bytes.len() && bytes[i] == b'.' {
                    is_float = true;
                    i += 1;
                    while i < bytes.len() && bytes[i].is_ascii_digit() {
                        i += 1;
                    }
                }
                let text = &input[start..i];
                if is_float {
                    let f = text
                        .parse::<f64>()
                        .map_err(|_| format!("invalid float '{text}'"))?;
                    toks.push(Tok::Float(f));
                } else {
                    let n = text
                        .parse::<i64>()
                        .map_err(|_| format!("invalid int '{text}'"))?;
                    toks.push(Tok::Int(n));
                }
            }
            _ if b.is_ascii_alphabetic() || b == b'_' => {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                toks.push(Tok::Ident(input[start..i].to_string()));
            }
            _ => return Err(format!("unexpected sql character '{}'", b as char)),
        }
    }
    Ok(toks)
}

#[derive(Debug, Clone)]
enum Expr {
    Lit(SqlVal),
    Param(usize),
    Col(Option<String>, String),
    Star,
    UnaryNot(Box<Expr>),
    UnaryNeg(Box<Expr>),
    IsNull(Box<Expr>, bool),
    BinOp(Box<Expr>, BinOp, Box<Expr>),
    Agg(String, Box<Expr>),
}

#[derive(Debug, Clone, Copy)]
enum BinOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Like,
    And,
    Or,
    Add,
    Sub,
    Mul,
    Div,
    Concat,
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
    param_idx: usize,
}

impl Parser {
    fn new(toks: Vec<Tok>) -> Self {
        Self {
            toks,
            pos: 0,
            param_idx: 0,
        }
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(self.peek(), Some(Tok::Ident(s)) if s.eq_ignore_ascii_case(kw))
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.is_kw(kw) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<(), String> {
        if self.eat_kw(kw) {
            Ok(())
        } else {
            Err(format!("expected SQL keyword {kw}"))
        }
    }

    fn expect_ident(&mut self) -> Result<String, String> {
        match self.next() {
            Some(Tok::Ident(s)) => Ok(s),
            other => Err(format!("expected identifier, got {other:?}")),
        }
    }

    fn expect_tok(&mut self, expected: Tok) -> Result<(), String> {
        match self.next() {
            Some(ref t) if *t == expected => Ok(()),
            other => Err(format!("expected {expected:?}, got {other:?}")),
        }
    }

    fn parse_expr(&mut self) -> Result<Expr, String> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_and()?;
        while self.eat_kw("OR") {
            let right = self.parse_and()?;
            left = Expr::BinOp(Box::new(left), BinOp::Or, Box::new(right));
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_not()?;
        while self.eat_kw("AND") {
            let right = self.parse_not()?;
            left = Expr::BinOp(Box::new(left), BinOp::And, Box::new(right));
        }
        Ok(left)
    }

    fn parse_not(&mut self) -> Result<Expr, String> {
        if self.eat_kw("NOT") {
            return Ok(Expr::UnaryNot(Box::new(self.parse_not()?)));
        }
        self.parse_cmp()
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_add()?;
        loop {
            if self.eat_kw("IS") {
                let negated = self.eat_kw("NOT");
                self.expect_kw("NULL")?;
                left = Expr::IsNull(Box::new(left), negated);
                continue;
            }
            if self.eat_kw("LIKE") {
                let right = self.parse_add()?;
                left = Expr::BinOp(Box::new(left), BinOp::Like, Box::new(right));
                continue;
            }
            let op = match self.peek() {
                Some(Tok::Eq) => Some(BinOp::Eq),
                Some(Tok::Ne) => Some(BinOp::Ne),
                Some(Tok::Lt) => Some(BinOp::Lt),
                Some(Tok::Le) => Some(BinOp::Le),
                Some(Tok::Gt) => Some(BinOp::Gt),
                Some(Tok::Ge) => Some(BinOp::Ge),
                _ => None,
            };
            if let Some(op) = op {
                self.pos += 1;
                let right = self.parse_add()?;
                left = Expr::BinOp(Box::new(left), op, Box::new(right));
            } else {
                break;
            }
        }
        Ok(left)
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Some(Tok::Plus) => Some(BinOp::Add),
                Some(Tok::Minus) => Some(BinOp::Sub),
                Some(Tok::Concat) => Some(BinOp::Concat),
                _ => None,
            };
            if let Some(op) = op {
                self.pos += 1;
                let right = self.parse_mul()?;
                left = Expr::BinOp(Box::new(left), op, Box::new(right));
            } else {
                break;
            }
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_primary()?;
        loop {
            let op = match self.peek() {
                Some(Tok::Star) => Some(BinOp::Mul),
                Some(Tok::Slash) => Some(BinOp::Div),
                _ => None,
            };
            if let Some(op) = op {
                self.pos += 1;
                let right = self.parse_primary()?;
                left = Expr::BinOp(Box::new(left), op, Box::new(right));
            } else {
                break;
            }
        }
        Ok(left)
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        match self.next() {
            Some(Tok::Int(n)) => Ok(Expr::Lit(SqlVal::Int(n))),
            Some(Tok::Float(f)) => Ok(Expr::Lit(SqlVal::Float(f))),
            Some(Tok::Str(s)) => Ok(Expr::Lit(SqlVal::Text(s))),
            Some(Tok::Param) => {
                let idx = self.param_idx;
                self.param_idx += 1;
                Ok(Expr::Param(idx))
            }
            Some(Tok::Star) => Ok(Expr::Star),
            Some(Tok::Minus) => Ok(Expr::UnaryNeg(Box::new(self.parse_primary()?))),
            Some(Tok::LParen) => {
                let e = self.parse_expr()?;
                self.expect_tok(Tok::RParen)?;
                Ok(e)
            }
            Some(Tok::Ident(s)) => {
                if s.eq_ignore_ascii_case("NULL") {
                    return Ok(Expr::Lit(SqlVal::Null));
                }
                if s.eq_ignore_ascii_case("TRUE") {
                    return Ok(Expr::Lit(SqlVal::Bool(true)));
                }
                if s.eq_ignore_ascii_case("FALSE") {
                    return Ok(Expr::Lit(SqlVal::Bool(false)));
                }
                if matches!(self.peek(), Some(Tok::LParen)) {
                    self.pos += 1;
                    let arg = if matches!(self.peek(), Some(Tok::Star)) {
                        self.pos += 1;
                        Expr::Star
                    } else {
                        self.parse_expr()?
                    };
                    self.expect_tok(Tok::RParen)?;
                    return Ok(Expr::Agg(s.to_ascii_uppercase(), Box::new(arg)));
                }
                if matches!(self.peek(), Some(Tok::Dot)) {
                    self.pos += 1;
                    let col = self.expect_ident()?;
                    return Ok(Expr::Col(Some(s), col));
                }
                Ok(Expr::Col(None, s))
            }
            other => Err(format!("unexpected SQL token {other:?}")),
        }
    }
}

type RowEnv = Vec<(Option<String>, String, SqlVal)>;

fn lookup_col(env: &[(Option<String>, String, SqlVal)], tbl: &Option<String>, col: &str) -> SqlVal {
    if let Some(t) = tbl {
        for (et, ec, v) in env {
            if et.as_deref().is_some_and(|x| x.eq_ignore_ascii_case(t))
                && ec.eq_ignore_ascii_case(col)
            {
                return v.clone();
            }
        }
    }
    for (_, ec, v) in env {
        if ec.eq_ignore_ascii_case(col) {
            return v.clone();
        }
    }
    SqlVal::Null
}

fn eval_expr(expr: &Expr, env: &[(Option<String>, String, SqlVal)], params: &[SqlVal]) -> SqlVal {
    match expr {
        Expr::Lit(v) => v.clone(),
        Expr::Param(idx) => params.get(*idx).cloned().unwrap_or(SqlVal::Null),
        Expr::Col(t, c) => lookup_col(env, t, c),
        Expr::Star => SqlVal::Int(1),
        Expr::UnaryNot(e) => SqlVal::Bool(!eval_expr(e, env, params).is_truthy()),
        Expr::UnaryNeg(e) => match eval_expr(e, env, params) {
            SqlVal::Int(n) => SqlVal::Int(-n),
            SqlVal::Float(f) => SqlVal::Float(-f),
            _ => SqlVal::Null,
        },
        Expr::IsNull(e, negated) => {
            let is_null = matches!(eval_expr(e, env, params), SqlVal::Null);
            SqlVal::Bool(if *negated { !is_null } else { is_null })
        }
        Expr::Agg(_, inner) => eval_expr(inner, env, params),
        Expr::BinOp(l, op, r) => {
            let lv = eval_expr(l, env, params);
            let rv = eval_expr(r, env, params);
            match op {
                BinOp::And => SqlVal::Bool(lv.is_truthy() && rv.is_truthy()),
                BinOp::Or => SqlVal::Bool(lv.is_truthy() || rv.is_truthy()),
                BinOp::Eq => SqlVal::Bool(lv.cmp_val(&rv) == Ordering::Equal),
                BinOp::Ne => SqlVal::Bool(lv.cmp_val(&rv) != Ordering::Equal),
                BinOp::Lt => SqlVal::Bool(lv.cmp_val(&rv) == Ordering::Less),
                BinOp::Le => SqlVal::Bool(lv.cmp_val(&rv) != Ordering::Greater),
                BinOp::Gt => SqlVal::Bool(lv.cmp_val(&rv) == Ordering::Greater),
                BinOp::Ge => SqlVal::Bool(lv.cmp_val(&rv) != Ordering::Less),
                BinOp::Like => SqlVal::Bool(sql_like(&lv.as_text(), &rv.as_text())),
                BinOp::Concat => SqlVal::Text(format!("{}{}", lv.as_text(), rv.as_text())),
                BinOp::Add => arith_op(&lv, &rv, |a, b| a + b, |a, b| a + b),
                BinOp::Sub => arith_op(&lv, &rv, |a, b| a - b, |a, b| a - b),
                BinOp::Mul => arith_op(&lv, &rv, |a, b| a * b, |a, b| a * b),
                BinOp::Div => match (lv.as_f64(), rv.as_f64()) {
                    (Some(a), Some(b)) if b != 0.0 => SqlVal::Float(a / b),
                    _ => SqlVal::Null,
                },
            }
        }
    }
}

fn arith_op(
    lv: &SqlVal,
    rv: &SqlVal,
    int_op: fn(i64, i64) -> i64,
    flt_op: fn(f64, f64) -> f64,
) -> SqlVal {
    match (lv, rv) {
        (SqlVal::Int(a), SqlVal::Int(b)) => SqlVal::Int(int_op(*a, *b)),
        _ => match (lv.as_f64(), rv.as_f64()) {
            (Some(a), Some(b)) => SqlVal::Float(flt_op(a, b)),
            _ => SqlVal::Null,
        },
    }
}

fn sql_like(text: &str, pattern: &str) -> bool {
    let t: Vec<char> = text.chars().collect();
    let p: Vec<char> = pattern.chars().collect();
    let mut dp = vec![vec![false; p.len() + 1]; t.len() + 1];
    dp[0][0] = true;
    for j in 1..=p.len() {
        if p[j - 1] == '%' {
            dp[0][j] = dp[0][j - 1];
        }
    }
    for i in 1..=t.len() {
        for j in 1..=p.len() {
            dp[i][j] = if p[j - 1] == '%' {
                dp[i][j - 1] || dp[i - 1][j]
            } else if p[j - 1] == '_' || p[j - 1].eq_ignore_ascii_case(&t[i - 1]) {
                dp[i - 1][j - 1]
            } else {
                false
            };
        }
    }
    dp[t.len()][p.len()]
}

fn eval_agg_expr(expr: &Expr, group: &[RowEnv], params: &[SqlVal]) -> SqlVal {
    match expr {
        Expr::Agg(func, arg) => match func.as_str() {
            "COUNT" => {
                if matches!(**arg, Expr::Star) {
                    SqlVal::Int(group.len() as i64)
                } else {
                    let c = group
                        .iter()
                        .filter(|env| !matches!(eval_expr(arg, env, params), SqlVal::Null))
                        .count();
                    SqlVal::Int(c as i64)
                }
            }
            "SUM" => {
                let mut sum_i = 0i64;
                let mut sum_f = 0.0f64;
                let mut has_float = false;
                let mut any = false;
                for env in group {
                    match eval_expr(arg, env, params) {
                        SqlVal::Int(n) => {
                            sum_i += n;
                            sum_f += n as f64;
                            any = true;
                        }
                        SqlVal::Float(f) => {
                            has_float = true;
                            sum_f += f;
                            any = true;
                        }
                        _ => {}
                    }
                }
                if !any {
                    SqlVal::Null
                } else if has_float {
                    SqlVal::Float(sum_f)
                } else {
                    SqlVal::Int(sum_i)
                }
            }
            "AVG" => {
                let mut sum = 0.0f64;
                let mut cnt = 0usize;
                for env in group {
                    if let Some(v) = eval_expr(arg, env, params).as_f64() {
                        sum += v;
                        cnt += 1;
                    }
                }
                if cnt == 0 {
                    SqlVal::Null
                } else {
                    SqlVal::Float(sum / cnt as f64)
                }
            }
            "MIN" => group
                .iter()
                .map(|env| eval_expr(arg, env, params))
                .filter(|v| !matches!(v, SqlVal::Null))
                .min_by(|a, b| a.cmp_val(b))
                .unwrap_or(SqlVal::Null),
            "MAX" => group
                .iter()
                .map(|env| eval_expr(arg, env, params))
                .filter(|v| !matches!(v, SqlVal::Null))
                .max_by(|a, b| a.cmp_val(b))
                .unwrap_or(SqlVal::Null),
            _ => group
                .first()
                .map(|env| eval_expr(arg, env, params))
                .unwrap_or(SqlVal::Null),
        },
        other => group
            .first()
            .map(|env| eval_expr(other, env, params))
            .unwrap_or(SqlVal::Null),
    }
}

fn contains_agg(expr: &Expr) -> bool {
    match expr {
        Expr::Agg(_, _) => true,
        Expr::UnaryNot(e) | Expr::UnaryNeg(e) | Expr::IsNull(e, _) => contains_agg(e),
        Expr::BinOp(l, _, r) => contains_agg(l) || contains_agg(r),
        _ => false,
    }
}

fn exec_statement_on_db(db: &mut SqlDb, sql: &str, raw_params: &[String]) -> Result<i64, String> {
    let toks = tokenize(sql)?;
    if toks.is_empty() {
        return Ok(0);
    }
    let params: Vec<SqlVal> = raw_params.iter().map(|s| SqlVal::from_param(s)).collect();
    let mut p = Parser::new(toks);

    if p.eat_kw("BEGIN") {
        let _ = p.eat_kw("TRANSACTION");
        if db.tx_backup.is_none() {
            db.tx_backup = Some(TxBackup {
                tables: db.tables.clone(),
                indexes: db.indexes.clone(),
            });
            db.tx_wal_ops.clear();
        }
        return Ok(0);
    }
    if p.eat_kw("COMMIT") {
        db.tx_backup = None;
        return Ok(0);
    }
    if p.eat_kw("ROLLBACK") {
        if let Some(backup) = db.tx_backup.take() {
            db.tables = backup.tables;
            db.indexes = backup.indexes;
        }
        db.tx_wal_ops.clear();
        return Ok(0);
    }
    if p.eat_kw("CREATE") {
        let unique = p.eat_kw("UNIQUE");
        if unique || p.is_kw("INDEX") {
            p.expect_kw("INDEX")?;
            let if_not_exists = if p.eat_kw("IF") {
                p.expect_kw("NOT")?;
                p.expect_kw("EXISTS")?;
                true
            } else {
                false
            };
            let idx_name = p.expect_ident()?;
            let idx_key = idx_name.to_ascii_lowercase();
            p.expect_kw("ON")?;
            let tbl_name = p.expect_ident()?;
            let tbl_key = tbl_name.to_ascii_lowercase();
            p.expect_tok(Tok::LParen)?;
            let col_name = p.expect_ident()?;
            p.expect_tok(Tok::RParen)?;
            if db.indexes.contains_key(&idx_key) {
                if if_not_exists {
                    return Ok(0);
                }
                return Err(format!("index '{idx_name}' already exists"));
            }
            let tbl = db
                .tables
                .get(&tbl_key)
                .ok_or_else(|| format!("no such table '{tbl_name}'"))?;
            let col_idx = tbl
                .columns
                .iter()
                .position(|c| c.name.eq_ignore_ascii_case(&col_name))
                .ok_or_else(|| format!("no such column '{col_name}' on table '{tbl_name}'"))?;
            let mut idx = IndexDef {
                name: idx_name,
                table: tbl_key,
                column: col_name,
                col_idx,
                unique,
                tree: BTreeMap::new(),
            };
            idx.rebuild(tbl)?;
            db.indexes.insert(idx_key, idx);
            return Ok(0);
        }
        p.expect_kw("TABLE")?;
        let if_not_exists = if p.eat_kw("IF") {
            p.expect_kw("NOT")?;
            p.expect_kw("EXISTS")?;
            true
        } else {
            false
        };
        let name = p.expect_ident()?;
        let key = name.to_ascii_lowercase();
        p.expect_tok(Tok::LParen)?;
        let mut columns = Vec::new();
        while !matches!(p.peek(), Some(Tok::RParen) | None) {
            let col_name = p.expect_ident()?;
            let mut primary_key = false;
            let mut auto_increment = false;
            let mut default_val = None;
            // Consume optional type name and constraints until ',' or ')'
            let mut depth = 0usize;
            while let Some(tok) = p.peek() {
                if depth == 0 && matches!(tok, Tok::Comma | Tok::RParen) {
                    break;
                }
                if matches!(tok, Tok::LParen) {
                    depth += 1;
                    p.pos += 1;
                    continue;
                }
                if matches!(tok, Tok::RParen) {
                    depth = depth.saturating_sub(1);
                    p.pos += 1;
                    continue;
                }
                if p.eat_kw("PRIMARY") {
                    let _ = p.eat_kw("KEY");
                    primary_key = true;
                } else if p.eat_kw("AUTOINCREMENT") {
                    auto_increment = true;
                } else if p.eat_kw("DEFAULT") {
                    let expr = p.parse_primary()?;
                    default_val = Some(eval_expr(&expr, &[], &params));
                } else {
                    p.pos += 1;
                }
            }
            columns.push(ColumnDef {
                name: col_name,
                primary_key,
                auto_increment,
                default_val,
            });
            if matches!(p.peek(), Some(Tok::Comma)) {
                p.pos += 1;
            }
        }
        p.expect_tok(Tok::RParen)?;
        if db.tables.contains_key(&key) {
            if if_not_exists {
                return Ok(0);
            }
            return Err(format!("table '{name}' already exists"));
        }
        db.tables.insert(
            key,
            Table {
                name,
                columns,
                rows: Vec::new(),
                next_id: 1,
            },
        );
        return Ok(0);
    }
    if p.eat_kw("DROP") {
        if p.eat_kw("INDEX") {
            let if_exists = if p.eat_kw("IF") {
                p.expect_kw("EXISTS")?;
                true
            } else {
                false
            };
            let name = p.expect_ident()?;
            let key = name.to_ascii_lowercase();
            if db.indexes.remove(&key).is_none() && !if_exists {
                return Err(format!("index '{name}' does not exist"));
            }
            return Ok(0);
        }
        p.expect_kw("TABLE")?;
        let if_exists = if p.eat_kw("IF") {
            p.expect_kw("EXISTS")?;
            true
        } else {
            false
        };
        let name = p.expect_ident()?;
        let key = name.to_ascii_lowercase();
        if db.tables.remove(&key).is_none() && !if_exists {
            return Err(format!("table '{name}' does not exist"));
        }
        db.indexes.retain(|_, idx| !idx.table.eq_ignore_ascii_case(&key));
        return Ok(0);
    }
    if p.eat_kw("INSERT") {
        let replace = if p.eat_kw("OR") {
            p.expect_kw("REPLACE")?;
            true
        } else {
            false
        };
        p.expect_kw("INTO")?;
        let name = p.expect_ident()?;
        let key = name.to_ascii_lowercase();
        let col_names = if matches!(p.peek(), Some(Tok::LParen)) {
            p.pos += 1;
            let mut cols = Vec::new();
            while !matches!(p.peek(), Some(Tok::RParen) | None) {
                cols.push(p.expect_ident()?);
                if matches!(p.peek(), Some(Tok::Comma)) {
                    p.pos += 1;
                }
            }
            p.expect_tok(Tok::RParen)?;
            Some(cols)
        } else {
            None
        };
        p.expect_kw("VALUES")?;
        let mut value_rows = Vec::new();
        loop {
            p.expect_tok(Tok::LParen)?;
            let mut vals = Vec::new();
            while !matches!(p.peek(), Some(Tok::RParen) | None) {
                let expr = p.parse_expr()?;
                vals.push(eval_expr(&expr, &[], &params));
                if matches!(p.peek(), Some(Tok::Comma)) {
                    p.pos += 1;
                }
            }
            p.expect_tok(Tok::RParen)?;
            value_rows.push(vals);
            if matches!(p.peek(), Some(Tok::Comma)) {
                p.pos += 1;
            } else {
                break;
            }
        }
        let old_table = db
            .tables
            .get(&key)
            .cloned()
            .ok_or_else(|| format!("no such table '{name}'"))?;
        let tbl = db
            .tables
            .get_mut(&key)
            .ok_or_else(|| format!("no such table '{name}'"))?;
        let mut inserted = 0i64;
        for vals in value_rows {
            let mut full_row = Vec::with_capacity(tbl.columns.len());
            for (ci, col) in tbl.columns.iter().enumerate() {
                let val = if let Some(ref specified) = col_names {
                    if let Some(pos) = specified
                        .iter()
                        .position(|c| c.eq_ignore_ascii_case(&col.name))
                    {
                        vals.get(pos).cloned().unwrap_or(SqlVal::Null)
                    } else if col.auto_increment || (col.primary_key && col.default_val.is_none()) {
                        let id = tbl.next_id;
                        tbl.next_id += 1;
                        SqlVal::Int(id)
                    } else {
                        col.default_val.clone().unwrap_or(SqlVal::Null)
                    }
                } else {
                    vals.get(ci).cloned().unwrap_or_else(|| {
                        if col.auto_increment {
                            let id = tbl.next_id;
                            tbl.next_id += 1;
                            SqlVal::Int(id)
                        } else {
                            col.default_val.clone().unwrap_or(SqlVal::Null)
                        }
                    })
                };
                if (col.primary_key || col.auto_increment)
                    && let SqlVal::Int(n) = val
                    && n >= tbl.next_id
                {
                    tbl.next_id = n + 1;
                }
                full_row.push(val);
            }
            if replace
                && let Some(pk_idx) = tbl.columns.iter().position(|c| c.primary_key)
                && let Some(existing) = tbl
                    .rows
                    .iter_mut()
                    .find(|r| r[pk_idx].cmp_val(&full_row[pk_idx]) == Ordering::Equal)
            {
                *existing = full_row;
            } else {
                tbl.rows.push(full_row);
            }
            inserted += 1;
        }
        if let Err(err) = db.rebuild_indexes_for_table(&key) {
            db.tables.insert(key.clone(), old_table);
            let _ = db.rebuild_indexes_for_table(&key);
            return Err(err);
        }
        return Ok(inserted);
    }
    if p.eat_kw("UPDATE") {
        let name = p.expect_ident()?;
        let key = name.to_ascii_lowercase();
        p.expect_kw("SET")?;
        let mut assigns = Vec::new();
        loop {
            let col = p.expect_ident()?;
            p.expect_tok(Tok::Eq)?;
            let expr = p.parse_expr()?;
            assigns.push((col, expr));
            if matches!(p.peek(), Some(Tok::Comma)) {
                p.pos += 1;
            } else {
                break;
            }
        }
        let where_expr = if p.eat_kw("WHERE") {
            Some(p.parse_expr()?)
        } else {
            None
        };
        let old_table = db
            .tables
            .get(&key)
            .cloned()
            .ok_or_else(|| format!("no such table '{name}'"))?;
        let tbl = db
            .tables
            .get_mut(&key)
            .ok_or_else(|| format!("no such table '{name}'"))?;
        let mut updated = 0i64;
        for row in &mut tbl.rows {
            let env: RowEnv = tbl
                .columns
                .iter()
                .zip(row.iter())
                .map(|(c, v)| (Some(tbl.name.clone()), c.name.clone(), v.clone()))
                .collect();
            let matches = where_expr
                .as_ref()
                .map(|w| eval_expr(w, &env, &params).is_truthy())
                .unwrap_or(true);
            if matches {
                for (col, expr) in &assigns {
                    if let Some(ci) = tbl
                        .columns
                        .iter()
                        .position(|c| c.name.eq_ignore_ascii_case(col))
                    {
                        row[ci] = eval_expr(expr, &env, &params);
                    }
                }
                updated += 1;
            }
        }
        if let Err(err) = db.rebuild_indexes_for_table(&key) {
            db.tables.insert(key.clone(), old_table);
            let _ = db.rebuild_indexes_for_table(&key);
            return Err(err);
        }
        return Ok(updated);
    }
    if p.eat_kw("DELETE") {
        p.expect_kw("FROM")?;
        let name = p.expect_ident()?;
        let key = name.to_ascii_lowercase();
        let where_expr = if p.eat_kw("WHERE") {
            Some(p.parse_expr()?)
        } else {
            None
        };
        let tbl = db
            .tables
            .get_mut(&key)
            .ok_or_else(|| format!("no such table '{name}'"))?;
        let before = tbl.rows.len();
        tbl.rows.retain(|row| {
            let env: RowEnv = tbl
                .columns
                .iter()
                .zip(row.iter())
                .map(|(c, v)| (Some(tbl.name.clone()), c.name.clone(), v.clone()))
                .collect();
            !where_expr
                .as_ref()
                .map(|w| eval_expr(w, &env, &params).is_truthy())
                .unwrap_or(true)
        });
        let deleted = (before - tbl.rows.len()) as i64;
        db.rebuild_indexes_for_table(&key)?;
        return Ok(deleted);
    }

    Err(format!("unsupported SQL exec statement: {sql}"))
}

enum IndexLookup {
    Eq(IndexKey),
    Gt(IndexKey),
    Ge(IndexKey),
    Lt(IndexKey),
    Le(IndexKey),
}

struct IndexPlan {
    index_key: String,
    index_name: String,
    column: String,
    lookup: IndexLookup,
}

fn eval_const_expr(expr: &Expr, params: &[SqlVal]) -> Option<SqlVal> {
    match expr {
        Expr::Lit(v) => Some(v.clone()),
        Expr::Param(idx) => Some(params.get(*idx).cloned().unwrap_or(SqlVal::Null)),
        Expr::UnaryNeg(inner) => match eval_const_expr(inner, params)? {
            SqlVal::Int(n) => Some(SqlVal::Int(-n)),
            SqlVal::Float(f) => Some(SqlVal::Float(-f)),
            _ => None,
        },
        _ => None,
    }
}

fn find_index_for_col<'a>(
    db: &'a SqlDb,
    table_key: &str,
    table_alias: &str,
    tbl_qual: &Option<String>,
    col_name: &str,
) -> Option<(&'a String, &'a IndexDef)> {
    if let Some(q) = tbl_qual
        && !q.eq_ignore_ascii_case(table_key)
        && !q.eq_ignore_ascii_case(table_alias)
    {
        return None;
    }
    db.indexes.iter().find(|(_, idx)| {
        idx.table.eq_ignore_ascii_case(table_key) && idx.column.eq_ignore_ascii_case(col_name)
    })
}

fn plan_index_scan(
    db: &SqlDb,
    table_key: &str,
    table_alias: &str,
    expr: &Expr,
    params: &[SqlVal],
) -> Option<IndexPlan> {
    match expr {
        Expr::BinOp(l, BinOp::And, r) => plan_index_scan(db, table_key, table_alias, l, params)
            .or_else(|| plan_index_scan(db, table_key, table_alias, r, params)),
        Expr::BinOp(l, op, r) => {
            if let (Expr::Col(tq, col), Some(val)) = (&**l, eval_const_expr(r, params))
                && let Some((ikey, idef)) = find_index_for_col(db, table_key, table_alias, tq, col)
            {
                let key = IndexKey(val);
                let lookup = match op {
                    BinOp::Eq => Some(IndexLookup::Eq(key)),
                    BinOp::Gt => Some(IndexLookup::Gt(key)),
                    BinOp::Ge => Some(IndexLookup::Ge(key)),
                    BinOp::Lt => Some(IndexLookup::Lt(key)),
                    BinOp::Le => Some(IndexLookup::Le(key)),
                    _ => None,
                };
                if let Some(lookup) = lookup {
                    return Some(IndexPlan {
                        index_key: ikey.clone(),
                        index_name: idef.name.clone(),
                        column: idef.column.clone(),
                        lookup,
                    });
                }
            }
            if let (Some(val), Expr::Col(tq, col)) = (eval_const_expr(l, params), &**r)
                && let Some((ikey, idef)) = find_index_for_col(db, table_key, table_alias, tq, col)
            {
                let key = IndexKey(val);
                let lookup = match op {
                    BinOp::Eq => Some(IndexLookup::Eq(key)),
                    BinOp::Gt => Some(IndexLookup::Lt(key)),
                    BinOp::Ge => Some(IndexLookup::Le(key)),
                    BinOp::Lt => Some(IndexLookup::Gt(key)),
                    BinOp::Le => Some(IndexLookup::Ge(key)),
                    _ => None,
                };
                if let Some(lookup) = lookup {
                    return Some(IndexPlan {
                        index_key: ikey.clone(),
                        index_name: idef.name.clone(),
                        column: idef.column.clone(),
                        lookup,
                    });
                }
            }
            None
        }
        _ => None,
    }
}

fn collect_indexed_row_ids(idx: &IndexDef, lookup: &IndexLookup) -> Vec<usize> {
    let mut ids = Vec::new();
    match lookup {
        IndexLookup::Eq(k) => {
            if let Some(list) = idx.tree.get(k) {
                ids.extend_from_slice(list);
            }
        }
        IndexLookup::Gt(k) => {
            for (_, list) in idx.tree.range((Bound::Excluded(k.clone()), Bound::Unbounded)) {
                ids.extend_from_slice(list);
            }
        }
        IndexLookup::Ge(k) => {
            for (_, list) in idx.tree.range((Bound::Included(k.clone()), Bound::Unbounded)) {
                ids.extend_from_slice(list);
            }
        }
        IndexLookup::Lt(k) => {
            for (_, list) in idx.tree.range((Bound::Unbounded, Bound::Excluded(k.clone()))) {
                ids.extend_from_slice(list);
            }
        }
        IndexLookup::Le(k) => {
            for (_, list) in idx.tree.range((Bound::Unbounded, Bound::Included(k.clone()))) {
                ids.extend_from_slice(list);
            }
        }
    }
    ids.sort_unstable();
    ids.dedup();
    ids
}

fn query_rows_on_db(
    db: &SqlDb,
    sql: &str,
    raw_params: &[String],
) -> Result<Vec<Vec<(String, SqlVal)>>, String> {
    let toks = tokenize(sql)?;
    let params: Vec<SqlVal> = raw_params.iter().map(|s| SqlVal::from_param(s)).collect();
    let mut p = Parser::new(toks);
    let is_explain = p.eat_kw("EXPLAIN");
    if is_explain {
        let _ = p.eat_kw("QUERY");
        let _ = p.eat_kw("PLAN");
    }
    p.expect_kw("SELECT")?;
    let distinct = p.eat_kw("DISTINCT");

    let mut projections: Vec<(Expr, Option<String>)> = Vec::new();
    loop {
        let expr = p.parse_expr()?;
        let alias = if p.eat_kw("AS") {
            Some(p.expect_ident()?)
        } else if matches!(p.peek(), Some(Tok::Ident(s)) if !s.eq_ignore_ascii_case("FROM")) {
            Some(p.expect_ident()?)
        } else {
            None
        };
        projections.push((expr, alias));
        if matches!(p.peek(), Some(Tok::Comma)) {
            p.pos += 1;
        } else {
            break;
        }
    }

    struct JoinClause {
        is_left: bool,
        table_name: String,
        alias: String,
        on_expr: Expr,
    }

    let (base_info, joins) = if p.eat_kw("FROM") {
        let base_name = p.expect_ident()?;
        let base_alias = if p.eat_kw("AS") {
            p.expect_ident()?
        } else if matches!(
            p.peek(),
            Some(Tok::Ident(s))
                if !s.eq_ignore_ascii_case("WHERE")
                    && !s.eq_ignore_ascii_case("JOIN")
                    && !s.eq_ignore_ascii_case("INNER")
                    && !s.eq_ignore_ascii_case("LEFT")
                    && !s.eq_ignore_ascii_case("GROUP")
                    && !s.eq_ignore_ascii_case("ORDER")
                    && !s.eq_ignore_ascii_case("LIMIT")
        ) {
            p.expect_ident()?
        } else {
            base_name.clone()
        };
        let mut jlist = Vec::new();
        loop {
            let is_left = if p.eat_kw("LEFT") {
                let _ = p.eat_kw("OUTER");
                p.expect_kw("JOIN")?;
                true
            } else if p.eat_kw("INNER") {
                p.expect_kw("JOIN")?;
                false
            } else if p.eat_kw("JOIN") {
                false
            } else {
                break;
            };
            let join_name = p.expect_ident()?;
            let join_alias = if p.eat_kw("AS") {
                p.expect_ident()?
            } else if matches!(p.peek(), Some(Tok::Ident(s)) if !s.eq_ignore_ascii_case("ON")) {
                p.expect_ident()?
            } else {
                join_name.clone()
            };
            p.expect_kw("ON")?;
            let on_expr = p.parse_expr()?;
            jlist.push(JoinClause {
                is_left,
                table_name: join_name,
                alias: join_alias,
                on_expr,
            });
        }
        (Some((base_name, base_alias)), jlist)
    } else {
        (None, Vec::new())
    };

    let where_expr = if p.eat_kw("WHERE") {
        Some(p.parse_expr()?)
    } else {
        None
    };

    let index_plan = match (&base_info, joins.is_empty(), &where_expr) {
        (Some((bname, balias)), true, Some(wexpr)) => {
            plan_index_scan(db, &bname.to_ascii_lowercase(), balias, wexpr, &params)
        }
        _ => None,
    };

    if is_explain {
        let table_label = base_info
            .as_ref()
            .map(|(n, _)| n.clone())
            .unwrap_or_default();
        let (plan_text, scan_type, index_name) = if let Some(ref ip) = index_plan {
            (
                format!(
                    "INDEX SCAN USING {} ON {} ({})",
                    ip.index_name, table_label, ip.column
                ),
                "INDEX_SCAN".to_string(),
                ip.index_name.clone(),
            )
        } else if !table_label.is_empty() {
            (
                format!("FULL TABLE SCAN ON {table_label}"),
                "FULL_SCAN".to_string(),
                String::new(),
            )
        } else {
            (
                "CONSTANT PROJECTION".to_string(),
                "CONSTANT".to_string(),
                String::new(),
            )
        };
        return Ok(vec![vec![
            ("plan".to_string(), SqlVal::Text(plan_text)),
            ("scanType".to_string(), SqlVal::Text(scan_type)),
            ("index".to_string(), SqlVal::Text(index_name)),
            ("table".to_string(), SqlVal::Text(table_label)),
        ]]);
    }

    let mut combined_envs: Vec<RowEnv> = if let Some((base_name, base_alias)) = base_info {
        let base_key = base_name.to_ascii_lowercase();
        let base_tbl = db
            .tables
            .get(&base_key)
            .ok_or_else(|| format!("no such table '{base_name}'"))?;
        let mut envs: Vec<RowEnv> = if let Some(ref ip) = index_plan
            && let Some(idx_def) = db.indexes.get(&ip.index_key)
        {
            let row_ids = collect_indexed_row_ids(idx_def, &ip.lookup);
            row_ids
                .into_iter()
                .filter_map(|ri| base_tbl.rows.get(ri))
                .map(|r| {
                    base_tbl
                        .columns
                        .iter()
                        .zip(r.iter())
                        .map(|(c, v)| (Some(base_alias.clone()), c.name.clone(), v.clone()))
                        .collect()
                })
                .collect()
        } else {
            base_tbl
                .rows
                .iter()
                .map(|r| {
                    base_tbl
                        .columns
                        .iter()
                        .zip(r.iter())
                        .map(|(c, v)| (Some(base_alias.clone()), c.name.clone(), v.clone()))
                        .collect()
                })
                .collect()
        };

        for jc in joins {
            let join_tbl = db
                .tables
                .get(&jc.table_name.to_ascii_lowercase())
                .ok_or_else(|| format!("no such table '{}'", jc.table_name))?;
            let mut next_envs = Vec::new();
            for left_env in &envs {
                let mut matched_any = false;
                for rrow in &join_tbl.rows {
                    let mut merged = left_env.clone();
                    for (c, v) in join_tbl.columns.iter().zip(rrow.iter()) {
                        merged.push((Some(jc.alias.clone()), c.name.clone(), v.clone()));
                    }
                    if eval_expr(&jc.on_expr, &merged, &params).is_truthy() {
                        next_envs.push(merged);
                        matched_any = true;
                    }
                }
                if jc.is_left && !matched_any {
                    let mut merged = left_env.clone();
                    for c in &join_tbl.columns {
                        merged.push((Some(jc.alias.clone()), c.name.clone(), SqlVal::Null));
                    }
                    next_envs.push(merged);
                }
            }
            envs = next_envs;
        }
        envs
    } else {
        vec![Vec::new()]
    };

    if let Some(ref wexpr) = where_expr {
        combined_envs.retain(|env| eval_expr(wexpr, env, &params).is_truthy());
    }

    let mut group_cols = Vec::new();
    if p.eat_kw("GROUP") {
        p.expect_kw("BY")?;
        loop {
            group_cols.push(p.parse_expr()?);
            if matches!(p.peek(), Some(Tok::Comma)) {
                p.pos += 1;
            } else {
                break;
            }
        }
    }

    let having_expr = if p.eat_kw("HAVING") {
        Some(p.parse_expr()?)
    } else {
        None
    };

    let mut order_by: Vec<(Expr, bool)> = Vec::new();
    if p.eat_kw("ORDER") {
        p.expect_kw("BY")?;
        loop {
            let expr = p.parse_expr()?;
            let desc = if p.eat_kw("DESC") {
                true
            } else {
                let _ = p.eat_kw("ASC");
                false
            };
            order_by.push((expr, desc));
            if matches!(p.peek(), Some(Tok::Comma)) {
                p.pos += 1;
            } else {
                break;
            }
        }
    }

    let limit = if p.eat_kw("LIMIT") {
        match eval_expr(&p.parse_primary()?, &[], &params) {
            SqlVal::Int(n) => Some(n.max(0) as usize),
            _ => None,
        }
    } else {
        None
    };

    let offset = if p.eat_kw("OFFSET") {
        match eval_expr(&p.parse_primary()?, &[], &params) {
            SqlVal::Int(n) => n.max(0) as usize,
            _ => 0,
        }
    } else {
        0
    };

    let is_grouped = !group_cols.is_empty() || projections.iter().any(|(e, _)| contains_agg(e));

    let mut result_rows: Vec<(Vec<(String, SqlVal)>, Vec<SqlVal>)> = Vec::new();

    if is_grouped {
        let mut groups: BTreeMap<Vec<String>, Vec<RowEnv>> = BTreeMap::new();
        if group_cols.is_empty() {
            groups.insert(Vec::new(), combined_envs);
        } else {
            for env in combined_envs {
                let gkey: Vec<String> = group_cols
                    .iter()
                    .map(|g| eval_expr(g, &env, &params).as_text())
                    .collect();
                groups.entry(gkey).or_default().push(env);
            }
        }
        for (_, group_envs) in groups {
            if let Some(ref h) = having_expr
                && !eval_agg_expr(h, &group_envs, &params).is_truthy()
            {
                continue;
            }
            let mut out = Vec::new();
            for (idx, (expr, alias)) in projections.iter().enumerate() {
                let label = alias.clone().unwrap_or_else(|| expr_label(expr, idx));
                let val = eval_agg_expr(expr, &group_envs, &params);
                out.push((label, val));
            }
            let sort_keys: Vec<SqlVal> = order_by
                .iter()
                .map(|(oe, _)| {
                    if let Expr::Col(None, c) = oe
                        && let Some((_, v)) = out.iter().find(|(k, _)| k.eq_ignore_ascii_case(c))
                    {
                        return v.clone();
                    }
                    eval_agg_expr(oe, &group_envs, &params)
                })
                .collect();
            result_rows.push((out, sort_keys));
        }
    } else {
        for env in &combined_envs {
            let mut out = Vec::new();
            for (idx, (expr, alias)) in projections.iter().enumerate() {
                if matches!(expr, Expr::Star) {
                    for (_, col_name, val) in env {
                        out.push((col_name.clone(), val.clone()));
                    }
                } else {
                    let label = alias.clone().unwrap_or_else(|| expr_label(expr, idx));
                    let val = eval_expr(expr, env, &params);
                    out.push((label, val));
                }
            }
            let sort_keys: Vec<SqlVal> = order_by
                .iter()
                .map(|(oe, _)| {
                    if let Expr::Col(None, c) = oe
                        && let Some((_, v)) = out.iter().find(|(k, _)| k.eq_ignore_ascii_case(c))
                    {
                        return v.clone();
                    }
                    eval_expr(oe, env, &params)
                })
                .collect();
            result_rows.push((out, sort_keys));
        }
    }

    if !order_by.is_empty() {
        result_rows.sort_by(|a, b| {
            for (i, (_, desc)) in order_by.iter().enumerate() {
                let ord = a.1[i].cmp_val(&b.1[i]);
                if ord != Ordering::Equal {
                    return if *desc { ord.reverse() } else { ord };
                }
            }
            Ordering::Equal
        });
    }

    let mut rows: Vec<Vec<(String, SqlVal)>> = result_rows.into_iter().map(|(r, _)| r).collect();
    if distinct {
        let mut seen = BTreeSet::new();
        rows.retain(|r| {
            let key: Vec<String> = r.iter().map(|(k, v)| format!("{k}={}", v.as_text())).collect();
            seen.insert(key)
        });
    }
    if offset > 0 {
        if offset >= rows.len() {
            rows.clear();
        } else {
            rows.drain(..offset);
        }
    }
    if let Some(lim) = limit {
        rows.truncate(lim);
    }
    Ok(rows)
}

fn expr_label(expr: &Expr, idx: usize) -> String {
    match expr {
        Expr::Col(_, c) => c.clone(),
        Expr::Agg(func, _) => func.to_ascii_lowercase(),
        _ => format!("col_{idx}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn btree_secondary_index_explain_and_acid_wal_recovery() {
        // 1. B-Tree UNIQUE index + EXPLAIN plan verification + range scan
        let h = open_memory();
        exec(
            h,
            "CREATE TABLE users (id INTEGER PRIMARY KEY, email TEXT, score INTEGER)",
            &[],
        )
        .unwrap();
        exec(
            h,
            "INSERT INTO users (id, email, score) VALUES (1, 'a@x.dev', 10), (2, 'b@x.dev', 40), (3, 'c@x.dev', 85)",
            &[],
        )
        .unwrap();

        let before = query_json(h, "EXPLAIN SELECT email FROM users WHERE score >= 40", &[]).unwrap();
        assert!(before.contains("FULL TABLE SCAN"), "before: {before}");

        exec(h, "CREATE UNIQUE INDEX idx_users_email ON users (email)", &[]).unwrap();
        exec(h, "CREATE INDEX idx_users_score ON users (score)", &[]).unwrap();

        let dup = exec(
            h,
            "INSERT INTO users (id, email, score) VALUES (4, 'a@x.dev', 99)",
            &[],
        );
        assert!(dup.is_err(), "duplicate UNIQUE index insert must fail");

        let plan = query_json(h, "EXPLAIN SELECT email FROM users WHERE score >= 40", &[]).unwrap();
        assert!(plan.contains("INDEX SCAN USING idx_users_score"), "plan: {plan}");

        let range_rows = query_json(
            h,
            "SELECT email FROM users WHERE score >= 40 ORDER BY score ASC",
            &[],
        )
        .unwrap();
        assert_eq!(range_rows, r#"[{"email":"b@x.dev"},{"email":"c@x.dev"}]"#);

        let eq_rows = query_json(h, "SELECT id FROM users WHERE email = 'b@x.dev'", &[]).unwrap();
        assert_eq!(eq_rows, r#"[{"id":2}]"#);
        close(h);

        // 2. ACID WAL crash recovery with torn trailing frame + checkpoint
        let dir = std::env::temp_dir().join(format!(
            "clarity_sql_wal_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_file = dir.join("ledger.db");
        let db_str = db_file.to_string_lossy().to_string();

        let f1 = open_file(&db_str).unwrap();
        exec(f1, "CREATE TABLE ledger (id INTEGER PRIMARY KEY, amt INTEGER)", &[]).unwrap();
        exec(f1, "INSERT INTO ledger (id, amt) VALUES (1, 100)", &[]).unwrap();
        begin(f1).unwrap();
        exec(f1, "INSERT INTO ledger (id, amt) VALUES (2, 250)", &[]).unwrap();
        commit(f1).unwrap();
        // Simulate abrupt crash BEFORE checkpoint by dropping handle without checkpointing,
        // and appending a torn WAL frame with bad CRC.
        {
            let mut guard = db_registry().lock().unwrap_or_else(|e| e.into_inner());
            guard.remove(&f1);
        }
        let wp = wal_path(&db_file);
        assert!(wp.exists(), "WAL file must exist before checkpoint");
        {
            let mut wf = OpenOptions::new().append(true).open(&wp).unwrap();
            wf.write_all(b"WAL1 deadbeef 99 {\"tx\":[{\"sql\":\"INSERT INTO ledger VALUES (99, 999)\"\n")
                .unwrap();
        }

        // Reopen: must recover rows 1 and 2 from valid CRC frames and ignore torn frame!
        let f2 = open_file(&db_str).unwrap();
        let recovered = query_json(f2, "SELECT id, amt FROM ledger ORDER BY id ASC", &[]).unwrap();
        assert_eq!(recovered, r#"[{"id":1,"amt":100},{"id":2,"amt":250}]"#);
        checkpoint(f2).unwrap();
        assert!(!wp.exists(), "WAL file must be cleared after checkpoint");
        close(f2);

        // Reopen after checkpoint: base snapshot alone preserves all rows.
        let f3 = open_file(&db_str).unwrap();
        let persisted = query_json(f3, "SELECT id, amt FROM ledger ORDER BY id ASC", &[]).unwrap();
        assert_eq!(persisted, r#"[{"id":1,"amt":100},{"id":2,"amt":250}]"#);
        close(f3);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
