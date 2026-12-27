//! Persistent binary-framed host stdlib coprocessor (`clarity __native-rt`).
//!
//! Direct-native Linux x86_64 ELF64 binaries compiled via `clarity compile` lazily
//! launch `clarity __native-rt` over stdin/stdout pipes whenever they invoke any
//! `clarity:*` or `node:*` built-in (`IrInst::HostStdCall`).
//!
//! 100% safe Rust (`#![forbid(unsafe_code)]`), zero external dependencies.

use std::collections::BTreeMap;
use std::io::{self, BufReader, BufWriter, Read, Write};

use crate::ir::HostValKind;
use crate::runtime::{Value, eval_host_std_call};

struct HandleStore {
    next_id: i64,
    values: BTreeMap<i64, Value>,
}

impl HandleStore {
    fn new() -> Self {
        Self {
            next_id: 1,
            values: BTreeMap::new(),
        }
    }

    fn insert(&mut self, value: Value) -> i64 {
        let id = self.next_id;
        self.next_id += 1;
        self.values.insert(id, value);
        id
    }

    fn get(&self, id: i64) -> Value {
        self.values.get(&id).cloned().unwrap_or(Value::Int(id))
    }
}

fn read_u8<R: Read>(r: &mut R) -> io::Result<u8> {
    let mut b = [0u8; 1];
    r.read_exact(&mut b)?;
    Ok(b[0])
}

fn read_u32<R: Read>(r: &mut R) -> io::Result<u32> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}

fn read_u64<R: Read>(r: &mut R) -> io::Result<u64> {
    let mut b = [0u8; 8];
    r.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

fn read_str<R: Read>(r: &mut R) -> io::Result<String> {
    let len = read_u32(r)? as usize;
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf)?;
    String::from_utf8(buf).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

fn write_str<W: Write>(w: &mut W, s: &str) -> io::Result<()> {
    let bytes = s.as_bytes();
    w.write_all(&(bytes.len() as u32).to_le_bytes())?;
    w.write_all(bytes)
}

fn result_inner_kind(kind: HostValKind) -> HostValKind {
    match kind {
        HostValKind::ResultInt => HostValKind::Int,
        HostValKind::ResultFloat => HostValKind::Float,
        HostValKind::ResultBool => HostValKind::Bool,
        HostValKind::ResultStr => HostValKind::Str,
        HostValKind::ResultListStr => HostValKind::ListStr,
        HostValKind::ResultOptStr => HostValKind::OptStr,
        _ => HostValKind::Str,
    }
}

fn decode_val<R: Read>(
    r: &mut R,
    kind: HostValKind,
    handles: &HandleStore,
) -> io::Result<Value> {
    match kind {
        HostValKind::Void => Ok(Value::Nothing),
        HostValKind::Int => Ok(Value::Int(read_u64(r)? as i64)),
        HostValKind::Float => Ok(Value::Float(f64::from_bits(read_u64(r)?))),
        HostValKind::Bool => Ok(Value::Bool(read_u64(r)? != 0)),
        HostValKind::Str => Ok(Value::Text(read_str(r)?)),
        HostValKind::ListStr => {
            let count = read_u32(r)? as usize;
            let mut items = Vec::with_capacity(count);
            for _ in 0..count {
                items.push(Value::Text(read_str(r)?));
            }
            Ok(Value::List(items))
        }
        HostValKind::ListInt => {
            let count = read_u32(r)? as usize;
            let mut items = Vec::with_capacity(count);
            for _ in 0..count {
                items.push(Value::Int(read_u64(r)? as i64));
            }
            Ok(Value::List(items))
        }
        HostValKind::Handle => Ok(handles.get(read_u64(r)? as i64)),
        HostValKind::ListHandle => {
            let count = read_u32(r)? as usize;
            let mut items = Vec::with_capacity(count);
            for _ in 0..count {
                items.push(handles.get(read_u64(r)? as i64));
            }
            Ok(Value::List(items))
        }
        HostValKind::ListListStr => {
            let outer = read_u32(r)? as usize;
            let mut rows = Vec::with_capacity(outer);
            for _ in 0..outer {
                rows.push(decode_val(r, HostValKind::ListStr, handles)?);
            }
            Ok(Value::List(rows))
        }
        HostValKind::OptStr => {
            let tag = read_u8(r)?;
            if tag == 0 {
                Ok(Value::Some(Box::new(Value::Text(read_str(r)?))))
            } else {
                Ok(Value::None)
            }
        }
        HostValKind::OptInt => {
            let tag = read_u8(r)?;
            if tag == 0 {
                Ok(Value::Some(Box::new(Value::Int(read_u64(r)? as i64))))
            } else {
                Ok(Value::None)
            }
        }
        HostValKind::ResultInt
        | HostValKind::ResultFloat
        | HostValKind::ResultBool
        | HostValKind::ResultStr
        | HostValKind::ResultListStr
        | HostValKind::ResultOptStr => {
            let tag = read_u8(r)?;
            if tag == 0 {
                let inner = decode_val(r, result_inner_kind(kind), handles)?;
                Ok(Value::Ok(Box::new(inner)))
            } else {
                Ok(Value::Err(Box::new(Value::Text(read_str(r)?))))
            }
        }
    }
}

fn encode_val<W: Write>(
    w: &mut W,
    val: Value,
    kind: HostValKind,
    handles: &mut HandleStore,
) -> io::Result<()> {
    match kind {
        HostValKind::Void => Ok(()),
        HostValKind::Int => {
            let n = val.as_int().unwrap_or(0);
            w.write_all(&n.to_le_bytes())
        }
        HostValKind::Float => {
            let f = val.as_float().unwrap_or(0.0);
            w.write_all(&f.to_bits().to_le_bytes())
        }
        HostValKind::Bool => {
            let b: u64 = if val.as_bool().unwrap_or(false) { 1 } else { 0 };
            w.write_all(&b.to_le_bytes())
        }
        HostValKind::Str => write_str(w, &val.as_text()),
        HostValKind::ListStr => {
            let items = match val {
                Value::List(xs) => xs,
                _ => Vec::new(),
            };
            w.write_all(&(items.len() as u32).to_le_bytes())?;
            for item in items {
                write_str(w, &item.as_text())?;
            }
            Ok(())
        }
        HostValKind::ListInt => {
            let items = match val {
                Value::List(xs) => xs,
                _ => Vec::new(),
            };
            w.write_all(&(items.len() as u32).to_le_bytes())?;
            for item in items {
                let n = item.as_int().unwrap_or(0);
                w.write_all(&n.to_le_bytes())?;
            }
            Ok(())
        }
        HostValKind::Handle => {
            let id = handles.insert(val);
            w.write_all(&id.to_le_bytes())
        }
        HostValKind::ListHandle => {
            let items = match val {
                Value::List(xs) => xs,
                _ => Vec::new(),
            };
            w.write_all(&(items.len() as u32).to_le_bytes())?;
            for item in items {
                let id = handles.insert(item);
                w.write_all(&id.to_le_bytes())?;
            }
            Ok(())
        }
        HostValKind::ListListStr => {
            let rows = match val {
                Value::List(xs) => xs,
                _ => Vec::new(),
            };
            w.write_all(&(rows.len() as u32).to_le_bytes())?;
            for row in rows {
                encode_val(w, row, HostValKind::ListStr, handles)?;
            }
            Ok(())
        }
        HostValKind::OptStr => match val {
            Value::Some(inner) => {
                w.write_all(&[0u8])?;
                write_str(w, &inner.as_text())
            }
            _ => w.write_all(&[1u8]),
        },
        HostValKind::OptInt => match val {
            Value::Some(inner) => {
                w.write_all(&[0u8])?;
                w.write_all(&inner.as_int().unwrap_or(0).to_le_bytes())
            }
            _ => w.write_all(&[1u8]),
        },
        HostValKind::ResultInt
        | HostValKind::ResultFloat
        | HostValKind::ResultBool
        | HostValKind::ResultStr
        | HostValKind::ResultListStr
        | HostValKind::ResultOptStr => match val {
            Value::Ok(inner) => {
                w.write_all(&[0u8])?;
                encode_val(w, *inner, result_inner_kind(kind), handles)
            }
            Value::Err(err_val) => {
                w.write_all(&[1u8])?;
                write_str(w, &err_val.as_text())
            }
            other => {
                w.write_all(&[0u8])?;
                encode_val(w, other, result_inner_kind(kind), handles)
            }
        },
    }
}

pub fn run_native_rt() -> i32 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut r = BufReader::new(stdin.lock());
    let mut w = BufWriter::new(stdout.lock());
    let mut handles = HandleStore::new();

    loop {
        let mut first = [0u8; 4];
        match r.read_exact(&mut first) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return 0,
            Err(_) => return 1,
        }
        let mod_len = u32::from_le_bytes(first) as usize;
        let mut mod_buf = vec![0u8; mod_len];
        if r.read_exact(&mut mod_buf).is_err() {
            return 1;
        }
        let Ok(module) = String::from_utf8(mod_buf) else {
            return 1;
        };
        let Ok(func) = read_str(&mut r) else {
            return 1;
        };
        let Ok(ret_kind_byte) = read_u8(&mut r) else {
            return 1;
        };
        let Some(ret_kind) = HostValKind::from_u8(ret_kind_byte) else {
            return 1;
        };
        let Ok(arg_count) = read_u8(&mut r) else {
            return 1;
        };
        let mut args = Vec::with_capacity(arg_count as usize);
        for _ in 0..arg_count {
            let Ok(kb) = read_u8(&mut r) else {
                return 1;
            };
            let Some(kind) = HostValKind::from_u8(kb) else {
                return 1;
            };
            match decode_val(&mut r, kind, &handles) {
                Ok(v) => args.push(v),
                Err(_) => return 1,
            }
        }

        match eval_host_std_call(&module, &func, args) {
            Ok(val) => {
                if w.write_all(&[0u8]).is_err()
                    || encode_val(&mut w, val, ret_kind, &mut handles).is_err()
                    || w.flush().is_err()
                {
                    return 1;
                }
            }
            Err(msg) => {
                if w.write_all(&[1u8]).is_err()
                    || write_str(&mut w, &msg).is_err()
                    || w.flush().is_err()
                {
                    return 1;
                }
            }
        }
    }
}
