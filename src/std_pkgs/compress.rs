//! Pure-Rust, zero-dependency, `#![forbid(unsafe_code)]` compression & archive codecs
//! backing `clarity:compress`:
//! - RFC 1951 Deflate (fixed-Huffman LZ77 compressor + full stored/fixed/dynamic Inflate decoder)
//! - RFC 1950 Zlib wrapper (used by PNG IDAT chunks)
//! - RFC 1952 Gzip (with IEEE CRC-32 + ISIZE verification)
//! - LZ4 block format
//! - POSIX ustar TAR archive pack/list/extract
//! - PKZIP archive pack/list/extract (STORE + DEFLATE)

use std::collections::BTreeMap;

use super::{adler32, crc32};

// ============================================================================
// RFC 1951 DEFLATE (Fixed-Huffman LZ77 Encoder + Full Decoder)
// ============================================================================

struct BitWriter {
    out: Vec<u8>,
    buf: u32,
    bits: u8,
}

impl BitWriter {
    fn new() -> Self {
        Self {
            out: Vec::new(),
            buf: 0,
            bits: 0,
        }
    }

    fn write_bits(&mut self, val: u32, count: u8) {
        self.buf |= (val & ((1u32 << count) - 1)) << self.bits;
        self.bits += count;
        while self.bits >= 8 {
            self.out.push((self.buf & 0xff) as u8);
            self.buf >>= 8;
            self.bits -= 8;
        }
    }

    fn write_rev_bits(&mut self, val: u32, count: u8) {
        let mut rev = 0u32;
        for i in 0..count {
            if (val & (1 << i)) != 0 {
                rev |= 1 << (count - 1 - i);
            }
        }
        self.write_bits(rev, count);
    }

    fn finish(mut self) -> Vec<u8> {
        if self.bits > 0 {
            self.out.push((self.buf & 0xff) as u8);
        }
        self.out
    }
}

fn write_fixed_litlen(bw: &mut BitWriter, sym: u16) {
    if sym <= 143 {
        bw.write_rev_bits(0b0011_0000 + sym as u32, 8);
    } else if sym <= 255 {
        bw.write_rev_bits(0b1_1001_0000 + (sym - 144) as u32, 9);
    } else if sym <= 279 {
        bw.write_rev_bits((sym - 256) as u32, 7);
    } else {
        bw.write_rev_bits(0b1100_0000 + (sym - 280) as u32, 8);
    }
}

const LEN_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LEN_EXTRA: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DIST_EXTRA: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

fn encode_len_sym(length: usize) -> (u16, u8, u32) {
    if length == 258 {
        return (285, 0, 0);
    }
    for i in (0..28).rev() {
        let base = LEN_BASE[i] as usize;
        if length >= base {
            return (257 + i as u16, LEN_EXTRA[i], (length - base) as u32);
        }
    }
    (257, 0, 0)
}

fn encode_dist_sym(dist: usize) -> (u8, u8, u32) {
    for i in (0..30).rev() {
        let base = DIST_BASE[i] as usize;
        if dist >= base {
            return (i as u8, DIST_EXTRA[i], (dist - base) as u32);
        }
    }
    (0, 0, 0)
}

/// Compresses raw bytes using RFC 1951 fixed-Huffman Deflate with LZ77 hash-chain matching.
pub fn deflate_compress(input: &[u8]) -> Vec<u8> {
    let mut bw = BitWriter::new();
    bw.write_bits(1, 1); // BFINAL = 1
    bw.write_bits(1, 2); // BTYPE = 01 (fixed Huffman)

    let mut head = vec![usize::MAX; 4096];
    let mut pos = 0usize;
    let n = input.len();
    while pos < n {
        let mut best_len = 0usize;
        let mut best_dist = 0usize;
        if pos + 3 <= n {
            let h = (((input[pos] as usize) << 8)
                ^ ((input[pos + 1] as usize) << 4)
                ^ (input[pos + 2] as usize))
                & 0xfff;
            let cand = head[h];
            head[h] = pos;
            if cand != usize::MAX && pos - cand <= 32_768 {
                let max_l = (n - pos).min(258);
                let mut l = 0usize;
                while l < max_l && input[cand + l] == input[pos + l] {
                    l += 1;
                }
                if l >= 3 {
                    best_len = l;
                    best_dist = pos - cand;
                }
            }
        }
        if best_len >= 3 {
            let (lsym, lextra, lval) = encode_len_sym(best_len);
            write_fixed_litlen(&mut bw, lsym);
            if lextra > 0 {
                bw.write_bits(lval, lextra);
            }
            let (dsym, dextra, dval) = encode_dist_sym(best_dist);
            bw.write_rev_bits(dsym as u32, 5);
            if dextra > 0 {
                bw.write_bits(dval, dextra);
            }
            // Insert intermediate positions into hash table for denser matches.
            let end = (pos + best_len).min(n.saturating_sub(2));
            for p in (pos + 1)..end {
                let h = (((input[p] as usize) << 8)
                    ^ ((input[p + 1] as usize) << 4)
                    ^ (input[p + 2] as usize))
                    & 0xfff;
                head[h] = p;
            }
            pos += best_len;
        } else {
            write_fixed_litlen(&mut bw, input[pos] as u16);
            pos += 1;
        }
    }
    write_fixed_litlen(&mut bw, 256); // EOB
    bw.finish()
}

struct BitReader<'a> {
    data: &'a [u8],
    pos: usize,
    buf: u32,
    bits: u8,
}

impl<'a> BitReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            pos: 0,
            buf: 0,
            bits: 0,
        }
    }

    fn read_bits(&mut self, count: u8) -> Result<u32, String> {
        while self.bits < count {
            if self.pos >= self.data.len() {
                return Err("unexpected end of deflate stream".to_string());
            }
            self.buf |= (self.data[self.pos] as u32) << self.bits;
            self.pos += 1;
            self.bits += 8;
        }
        let mask = if count == 32 { u32::MAX } else { (1u32 << count) - 1 };
        let val = self.buf & mask;
        self.buf >>= count;
        self.bits -= count;
        Ok(val)
    }

    fn align_byte(&mut self) {
        let drop = self.bits % 8;
        self.buf >>= drop;
        self.bits -= drop;
    }

    fn read_u16_le(&mut self) -> Result<u16, String> {
        let lo = self.read_bits(8)? as u16;
        let hi = self.read_bits(8)? as u16;
        Ok(lo | (hi << 8))
    }
}

struct HuffTable {
    counts: [u16; 16],
    symbols: Vec<u16>,
}

impl HuffTable {
    fn from_lengths(lengths: &[u8]) -> Result<Self, String> {
        let mut counts = [0u16; 16];
        for &l in lengths {
            if l as usize >= 16 {
                return Err("invalid Huffman code length".to_string());
            }
            if l > 0 {
                counts[l as usize] += 1;
            }
        }
        let mut offsets = [0usize; 16];
        let mut total = 0usize;
        for bits in 1..16 {
            offsets[bits] = total;
            total += counts[bits] as usize;
        }
        let mut symbols = vec![0u16; total];
        for (sym, &l) in lengths.iter().enumerate() {
            if l > 0 {
                let idx = offsets[l as usize];
                symbols[idx] = sym as u16;
                offsets[l as usize] += 1;
            }
        }
        Ok(Self { counts, symbols })
    }

    fn decode(&self, br: &mut BitReader<'_>) -> Result<u16, String> {
        let mut code = 0i32;
        let mut first = 0i32;
        let mut index = 0usize;
        for len in 1..16 {
            code |= br.read_bits(1)? as i32;
            let count = self.counts[len] as i32;
            if code - count < first {
                return Ok(self.symbols[index + (code - first) as usize]);
            }
            index += count as usize;
            first = (first + count) << 1;
            code <<= 1;
        }
        Err("invalid Huffman code in deflate stream".to_string())
    }
}

fn fixed_tables() -> (HuffTable, HuffTable) {
    let mut ll = [0u8; 288];
    for i in 0..=143 {
        ll[i] = 8;
    }
    for i in 144..=255 {
        ll[i] = 9;
    }
    for i in 256..=279 {
        ll[i] = 7;
    }
    for i in 280..=287 {
        ll[i] = 8;
    }
    let dist = [5u8; 32];
    (
        HuffTable::from_lengths(&ll).expect("fixed litlen"),
        HuffTable::from_lengths(&dist).expect("fixed dist"),
    )
}

/// Decompresses any RFC 1951 Deflate stream (stored, fixed Huffman, and dynamic Huffman blocks).
pub fn deflate_decompress(input: &[u8]) -> Result<Vec<u8>, String> {
    let mut br = BitReader::new(input);
    let mut out = Vec::new();
    const MAX_OUT: usize = 64 * 1024 * 1024;

    loop {
        let bfinal = br.read_bits(1)?;
        let btype = br.read_bits(2)?;
        match btype {
            0 => {
                br.align_byte();
                let len = br.read_u16_le()?;
                let nlen = br.read_u16_le()?;
                if len != !nlen {
                    return Err("corrupt stored deflate block length".to_string());
                }
                for _ in 0..len {
                    out.push(br.read_bits(8)? as u8);
                }
            }
            1 | 2 => {
                let (ll_tab, dist_tab) = if btype == 1 {
                    fixed_tables()
                } else {
                    const ORDER: [usize; 19] = [
                        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
                    ];
                    let hlit = br.read_bits(5)? as usize + 257;
                    let hdist = br.read_bits(5)? as usize + 1;
                    let hclen = br.read_bits(4)? as usize + 4;
                    let mut cl_lens = [0u8; 19];
                    for i in 0..hclen {
                        cl_lens[ORDER[i]] = br.read_bits(3)? as u8;
                    }
                    let cl_tab = HuffTable::from_lengths(&cl_lens)?;
                    let mut lens = Vec::with_capacity(hlit + hdist);
                    while lens.len() < hlit + hdist {
                        let sym = cl_tab.decode(&mut br)?;
                        match sym {
                            0..=15 => lens.push(sym as u8),
                            16 => {
                                let prev = *lens
                                    .last()
                                    .ok_or_else(|| "repeat with no previous length".to_string())?;
                                let rep = br.read_bits(2)? as usize + 3;
                                for _ in 0..rep {
                                    lens.push(prev);
                                }
                            }
                            17 => {
                                let rep = br.read_bits(3)? as usize + 3;
                                for _ in 0..rep {
                                    lens.push(0);
                                }
                            }
                            18 => {
                                let rep = br.read_bits(7)? as usize + 11;
                                for _ in 0..rep {
                                    lens.push(0);
                                }
                            }
                            _ => return Err("invalid dynamic code-length symbol".to_string()),
                        }
                    }
                    (
                        HuffTable::from_lengths(&lens[..hlit])?,
                        HuffTable::from_lengths(&lens[hlit..hlit + hdist])?,
                    )
                };

                loop {
                    let sym = ll_tab.decode(&mut br)?;
                    if sym < 256 {
                        out.push(sym as u8);
                    } else if sym == 256 {
                        break;
                    } else if sym <= 285 {
                        let li = (sym - 257) as usize;
                        let length =
                            LEN_BASE[li] as usize + br.read_bits(LEN_EXTRA[li])? as usize;
                        let dsym = dist_tab.decode(&mut br)? as usize;
                        if dsym >= 30 {
                            return Err("invalid distance symbol in deflate stream".to_string());
                        }
                        let dist =
                            DIST_BASE[dsym] as usize + br.read_bits(DIST_EXTRA[dsym])? as usize;
                        if dist == 0 || dist > out.len() {
                            return Err("deflate back-reference exceeds output buffer".to_string());
                        }
                        for _ in 0..length {
                            let b = out[out.len() - dist];
                            out.push(b);
                        }
                    } else {
                        return Err(format!("invalid deflate symbol {sym}"));
                    }
                    if out.len() > MAX_OUT {
                        return Err("deflate output exceeds safety cap".to_string());
                    }
                }
            }
            _ => return Err("invalid deflate block type 3".to_string()),
        }
        if bfinal != 0 {
            break;
        }
    }
    Ok(out)
}

/// RFC 1950 Zlib stream (CMF=0x78, FLG=0x01 + deflate payload + big-endian Adler-32).
pub fn zlib_compress(input: &[u8]) -> Vec<u8> {
    let deflated = deflate_compress(input);
    let mut out = Vec::with_capacity(2 + deflated.len() + 4);
    out.push(0x78);
    out.push(0x01);
    out.extend_from_slice(&deflated);
    out.extend_from_slice(&adler32(input).to_be_bytes());
    out
}

/// RFC 1950 Zlib decompression with header and Adler-32 verification.
pub fn zlib_decompress(input: &[u8]) -> Result<Vec<u8>, String> {
    if input.len() < 6 {
        return Err("zlib stream too short".to_string());
    }
    let cmf = input[0];
    let flg = input[1];
    if (cmf & 0x0f) != 8 || !(((cmf as u16) << 8 | flg as u16).is_multiple_of(31)) {
        return Err("invalid zlib header".to_string());
    }
    let start = if (flg & 0x20) != 0 { 6 } else { 2 };
    if input.len() < start + 4 {
        return Err("truncated zlib stream".to_string());
    }
    let raw = deflate_decompress(&input[start..input.len() - 4])?;
    let expected = u32::from_be_bytes([
        input[input.len() - 4],
        input[input.len() - 3],
        input[input.len() - 2],
        input[input.len() - 1],
    ]);
    let actual = adler32(&raw);
    if actual != expected {
        return Err(format!(
            "zlib adler32 mismatch (expected {expected:#x}, got {actual:#x})"
        ));
    }
    Ok(raw)
}

/// RFC 1952 Gzip compression with IEEE CRC-32 and ISIZE trailer.
pub fn gzip_compress(input: &[u8]) -> Vec<u8> {
    let deflated = deflate_compress(input);
    let mut out = Vec::with_capacity(10 + deflated.len() + 8);
    out.extend_from_slice(&[0x1f, 0x8b, 0x08, 0x00, 0, 0, 0, 0, 0x00, 0xff]);
    out.extend_from_slice(&deflated);
    out.extend_from_slice(&crc32(input).to_le_bytes());
    out.extend_from_slice(&(input.len() as u32).to_le_bytes());
    out
}

/// RFC 1952 Gzip decompression with header, CRC-32, and ISIZE verification.
pub fn gzip_decompress(input: &[u8]) -> Result<Vec<u8>, String> {
    if input.len() < 18 || input[0] != 0x1f || input[1] != 0x8b || input[2] != 0x08 {
        return Err("invalid gzip header".to_string());
    }
    let flg = input[3];
    let mut pos = 10usize;
    if (flg & 0x04) != 0 {
        if pos + 2 > input.len() {
            return Err("truncated gzip extra field".to_string());
        }
        let xlen = u16::from_le_bytes([input[pos], input[pos + 1]]) as usize;
        pos += 2 + xlen;
    }
    if (flg & 0x08) != 0 {
        while pos < input.len() && input[pos] != 0 {
            pos += 1;
        }
        pos += 1;
    }
    if (flg & 0x10) != 0 {
        while pos < input.len() && input[pos] != 0 {
            pos += 1;
        }
        pos += 1;
    }
    if (flg & 0x02) != 0 {
        pos += 2;
    }
    if pos + 8 > input.len() {
        return Err("truncated gzip stream".to_string());
    }
    let trailer_start = input.len() - 8;
    let payload = &input[pos..trailer_start];
    let decoded = deflate_decompress(payload)?;
    let expected_crc = u32::from_le_bytes([
        input[trailer_start],
        input[trailer_start + 1],
        input[trailer_start + 2],
        input[trailer_start + 3],
    ]);
    let expected_size = u32::from_le_bytes([
        input[trailer_start + 4],
        input[trailer_start + 5],
        input[trailer_start + 6],
        input[trailer_start + 7],
    ]);
    if crc32(&decoded) != expected_crc {
        return Err("gzip CRC-32 mismatch".to_string());
    }
    if (decoded.len() as u32) != expected_size {
        return Err("gzip ISIZE mismatch".to_string());
    }
    Ok(decoded)
}

// ============================================================================
// LZ4 Block Codec (Standard LZ4 Block Format)
// ============================================================================

pub fn lz4_compress(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut table = vec![usize::MAX; 4096];
    let mut anchor = 0usize;
    let mut pos = 0usize;
    let n = input.len();
    let limit = n.saturating_sub(5);

    while pos < limit {
        let mut match_pos = usize::MAX;
        if pos + 4 <= n {
            let v = u32::from_le_bytes([input[pos], input[pos + 1], input[pos + 2], input[pos + 3]]);
            let h = ((v.wrapping_mul(2_654_435_761)) >> 20) as usize & 0xfff;
            let cand = table[h];
            table[h] = pos;
            if cand != usize::MAX
                && pos - cand <= 65_535
                && input[cand..cand + 4] == input[pos..pos + 4]
            {
                match_pos = cand;
            }
        }
        if match_pos == usize::MAX {
            pos += 1;
            continue;
        }
        let lit_len = pos - anchor;
        let mut mlen = 4usize;
        while pos + mlen < limit && input[match_pos + mlen] == input[pos + mlen] {
            mlen += 1;
        }
        let tok_lit = lit_len.min(15) as u8;
        let tok_match = (mlen - 4).min(15) as u8;
        out.push((tok_lit << 4) | tok_match);
        if lit_len >= 15 {
            let mut rem = lit_len - 15;
            while rem >= 255 {
                out.push(255);
                rem -= 255;
            }
            out.push(rem as u8);
        }
        out.extend_from_slice(&input[anchor..pos]);
        let offset = (pos - match_pos) as u16;
        out.extend_from_slice(&offset.to_le_bytes());
        if mlen - 4 >= 15 {
            let mut rem = mlen - 4 - 15;
            while rem >= 255 {
                out.push(255);
                rem -= 255;
            }
            out.push(rem as u8);
        }
        pos += mlen;
        anchor = pos;
    }

    let lit_len = n - anchor;
    let tok_lit = lit_len.min(15) as u8;
    out.push(tok_lit << 4);
    if lit_len >= 15 {
        let mut rem = lit_len - 15;
        while rem >= 255 {
            out.push(255);
            rem -= 255;
        }
        out.push(rem as u8);
    }
    out.extend_from_slice(&input[anchor..n]);
    out
}

pub fn lz4_decompress(input: &[u8]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos < input.len() {
        let token = input[pos];
        pos += 1;
        let mut lit_len = (token >> 4) as usize;
        if lit_len == 15 {
            loop {
                if pos >= input.len() {
                    return Err("truncated lz4 literal length".to_string());
                }
                let b = input[pos] as usize;
                pos += 1;
                lit_len += b;
                if b != 255 {
                    break;
                }
            }
        }
        if pos + lit_len > input.len() {
            return Err("truncated lz4 literals".to_string());
        }
        out.extend_from_slice(&input[pos..pos + lit_len]);
        pos += lit_len;
        if pos >= input.len() {
            break;
        }
        if pos + 2 > input.len() {
            return Err("truncated lz4 offset".to_string());
        }
        let offset = u16::from_le_bytes([input[pos], input[pos + 1]]) as usize;
        pos += 2;
        if offset == 0 || offset > out.len() {
            return Err("invalid lz4 match offset".to_string());
        }
        let mut match_len = ((token & 0x0f) as usize) + 4;
        if (token & 0x0f) == 15 {
            loop {
                if pos >= input.len() {
                    return Err("truncated lz4 match length".to_string());
                }
                let b = input[pos] as usize;
                pos += 1;
                match_len += b;
                if b != 255 {
                    break;
                }
            }
        }
        for _ in 0..match_len {
            let b = out[out.len() - offset];
            out.push(b);
        }
    }
    Ok(out)
}

// ============================================================================
// POSIX ustar TAR Archive
// ============================================================================

pub fn tar_create(entries: &BTreeMap<String, Vec<u8>>) -> Vec<u8> {
    let mut out = Vec::new();
    for (name, data) in entries {
        let mut hdr = [0u8; 512];
        let name_bytes = name.as_bytes();
        let nlen = name_bytes.len().min(100);
        hdr[..nlen].copy_from_slice(&name_bytes[..nlen]);
        hdr[100..108].copy_from_slice(b"0000644\0");
        hdr[108..116].copy_from_slice(b"0000000\0");
        hdr[116..124].copy_from_slice(b"0000000\0");
        let size_oct = format!("{:011o}\0", data.len());
        hdr[124..136].copy_from_slice(size_oct.as_bytes());
        hdr[136..148].copy_from_slice(b"00000000000\0");
        hdr[148..156].copy_from_slice(b"        ");
        hdr[156] = b'0';
        hdr[257..263].copy_from_slice(b"ustar\0");
        hdr[263..265].copy_from_slice(b"00");
        let chksum: u32 = hdr.iter().map(|&b| b as u32).sum();
        let chk_oct = format!("{:06o}\0 ", chksum);
        hdr[148..156].copy_from_slice(chk_oct.as_bytes());
        out.extend_from_slice(&hdr);
        out.extend_from_slice(data);
        let rem = data.len() % 512;
        if rem != 0 {
            out.extend(std::iter::repeat_n(0u8, 512 - rem));
        }
    }
    out.extend(std::iter::repeat_n(0u8, 1024));
    out
}

pub fn tar_extract(archive: &[u8]) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let mut files = BTreeMap::new();
    let mut pos = 0usize;
    while pos + 512 <= archive.len() {
        let hdr = &archive[pos..pos + 512];
        if hdr.iter().all(|&b| b == 0) {
            break;
        }
        let name_end = hdr[..100].iter().position(|&b| b == 0).unwrap_or(100);
        let name = String::from_utf8_lossy(&hdr[..name_end]).into_owned();
        let size_str = String::from_utf8_lossy(&hdr[124..136])
            .trim_matches(|c: char| c == '\0' || c.is_ascii_whitespace())
            .to_string();
        let size = usize::from_str_radix(&size_str, 8)
            .map_err(|_| format!("invalid tar entry size '{size_str}'"))?;
        pos += 512;
        if pos + size > archive.len() {
            return Err("truncated tar entry payload".to_string());
        }
        files.insert(name, archive[pos..pos + size].to_vec());
        let padded = size.div_ceil(512) * 512;
        pos += padded;
    }
    Ok(files)
}

// ============================================================================
// PKZIP Archive (DEFLATE + STORE)
// ============================================================================

pub fn zip_create(entries: &BTreeMap<String, Vec<u8>>) -> Vec<u8> {
    let mut out = Vec::new();
    let mut central = Vec::new();
    let mut count = 0u16;

    for (name, data) in entries {
        let local_off = out.len() as u32;
        let name_b = name.as_bytes();
        let checksum = crc32(data);
        let compressed = deflate_compress(data);
        let (method, payload): (u16, &[u8]) = if compressed.len() < data.len() {
            (8, &compressed)
        } else {
            (0, data)
        };

        // Local file header
        out.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
        out.extend_from_slice(&20u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&method.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&checksum.to_le_bytes());
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        out.extend_from_slice(&(data.len() as u32).to_le_bytes());
        out.extend_from_slice(&(name_b.len() as u16).to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(name_b);
        out.extend_from_slice(payload);

        // Central directory header
        central.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
        central.extend_from_slice(&20u16.to_le_bytes());
        central.extend_from_slice(&20u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&method.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&checksum.to_le_bytes());
        central.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        central.extend_from_slice(&(data.len() as u32).to_le_bytes());
        central.extend_from_slice(&(name_b.len() as u16).to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u16.to_le_bytes());
        central.extend_from_slice(&0u32.to_le_bytes());
        central.extend_from_slice(&local_off.to_le_bytes());
        central.extend_from_slice(name_b);
        count = count.saturating_add(1);
    }

    let cd_off = out.len() as u32;
    let cd_len = central.len() as u32;
    out.extend_from_slice(&central);

    // End of central directory
    out.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&cd_len.to_le_bytes());
    out.extend_from_slice(&cd_off.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out
}

pub fn zip_extract(archive: &[u8]) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let mut files = BTreeMap::new();
    let mut pos = 0usize;
    while pos + 30 <= archive.len() {
        let sig = u32::from_le_bytes([
            archive[pos],
            archive[pos + 1],
            archive[pos + 2],
            archive[pos + 3],
        ]);
        if sig != 0x0403_4b50 {
            break;
        }
        let method = u16::from_le_bytes([archive[pos + 8], archive[pos + 9]]);
        let expected_crc = u32::from_le_bytes([
            archive[pos + 14],
            archive[pos + 15],
            archive[pos + 16],
            archive[pos + 17],
        ]);
        let comp_size = u32::from_le_bytes([
            archive[pos + 18],
            archive[pos + 19],
            archive[pos + 20],
            archive[pos + 21],
        ]) as usize;
        let name_len = u16::from_le_bytes([archive[pos + 26], archive[pos + 27]]) as usize;
        let extra_len = u16::from_le_bytes([archive[pos + 28], archive[pos + 29]]) as usize;
        let name_start = pos + 30;
        let data_start = name_start + name_len + extra_len;
        if data_start + comp_size > archive.len() {
            return Err("truncated zip entry".to_string());
        }
        let name = String::from_utf8_lossy(&archive[name_start..name_start + name_len]).into_owned();
        let raw = &archive[data_start..data_start + comp_size];
        let decoded = match method {
            0 => raw.to_vec(),
            8 => deflate_decompress(raw)?,
            other => return Err(format!("unsupported zip compression method {other}")),
        };
        if crc32(&decoded) != expected_crc {
            return Err(format!("zip CRC-32 mismatch for '{name}'"));
        }
        files.insert(name, decoded);
        pos = data_start + comp_size;
    }
    Ok(files)
}

// ============================================================================
// RFC 8878 Zstandard (Zstd) Frame Codec (Raw & RLE Blocks, Content Size Header)
// ============================================================================

const ZSTD_MAGIC: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];

/// Encodes bytes into an RFC 8878 spec-compliant Zstandard frame using RLE blocks for
/// repeated byte runs and Raw blocks for literal chunks (decodable by standard `zstd`).
pub fn zstd_compress(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len() + 16);
    out.extend_from_slice(&ZSTD_MAGIC);
    // Frame_Header_Descriptor:
    // Single_Segment_Flag (bit 5) = 1, Frame_Content_Size_Flag (bits 7..6) = 2 (4-byte FCS).
    let fhd: u8 = (2 << 6) | (1 << 5);
    out.push(fhd);
    out.extend_from_slice(&(input.len() as u32).to_le_bytes());

    if input.is_empty() {
        // Single empty final Raw block: Last_Block=1, Block_Type=0 (Raw), Block_Size=0
        let bh: u32 = 1;
        out.extend_from_slice(&bh.to_le_bytes()[..3]);
        return out;
    }

    const MAX_BLOCK: usize = 128 * 1024;
    let mut pos = 0usize;
    while pos < input.len() {
        // Detect RLE run of at least 8 identical bytes
        let b0 = input[pos];
        let mut run = 1usize;
        while pos + run < input.len() && run < MAX_BLOCK && input[pos + run] == b0 {
            run += 1;
        }
        if run >= 8 {
            let last = if pos + run >= input.len() { 1u32 } else { 0u32 };
            // Block_Type = 1 (RLE_Block)
            let bh = last | (1u32 << 1) | ((run as u32) << 3);
            out.extend_from_slice(&bh.to_le_bytes()[..3]);
            out.push(b0);
            pos += run;
            continue;
        }
        // Gather literal bytes until next >= 8 byte run or MAX_BLOCK
        let start = pos;
        pos += 1;
        while pos < input.len() && pos - start < MAX_BLOCK {
            let cur = input[pos];
            let mut ahead = 1usize;
            while pos + ahead < input.len() && ahead < 8 && input[pos + ahead] == cur {
                ahead += 1;
            }
            if ahead >= 8 {
                break;
            }
            pos += 1;
        }
        let chunk = &input[start..pos];
        let last = if pos >= input.len() { 1u32 } else { 0u32 };
        // Block_Type = 0 (Raw_Block)
        let bh = last | ((chunk.len() as u32) << 3);
        out.extend_from_slice(&bh.to_le_bytes()[..3]);
        out.extend_from_slice(chunk);
    }
    out
}

#[derive(Clone)]
struct ZstdFseEntry {
    symbol: u8,
    num_bits: u8,
    baseline: usize,
}

#[derive(Clone)]
struct ZstdFseTable {
    accuracy_log: u32,
    entries: Vec<ZstdFseEntry>,
}

#[derive(Clone)]
struct ZstdHuffTable {
    max_bits: u32,
    symbols: Vec<u8>,
    num_bits: Vec<u8>,
}

const ZSTD_DEFAULT_LL: [i16; 36] = [
    4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1,
    1, -1, -1, -1, -1,
];
const ZSTD_DEFAULT_OF: [i16; 29] = [
    1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1,
];
const ZSTD_DEFAULT_ML: [i16; 53] = [
    1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1,
];

const ZSTD_LL_BASE: [usize; 36] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 28, 32, 40, 48, 64,
    128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536,
];
const ZSTD_LL_BITS: [u32; 36] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10,
    11, 12, 13, 14, 15, 16,
];

const ZSTD_ML_BASE: [usize; 53] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 41, 43, 47, 51, 59, 67, 83, 99, 131, 259, 515, 1027,
    2051, 4099, 8195, 16387, 32771, 65539,
];
const ZSTD_ML_BITS: [u32; 53] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
];

struct ZstdRevBits<'a> {
    data: &'a [u8],
    bit_pos: usize,
}

impl<'a> ZstdRevBits<'a> {
    fn new(data: &'a [u8]) -> Result<Self, String> {
        let Some(&last) = data.last() else {
            return Err("empty Zstd backward bitstream".to_string());
        };
        if last == 0 {
            return Err("invalid Zstd backward bitstream sentinel".to_string());
        }
        let sentinel = 7 - last.leading_zeros() as usize;
        Ok(Self {
            data,
            bit_pos: (data.len() - 1) * 8 + sentinel,
        })
    }

    fn remaining(&self) -> usize {
        self.bit_pos
    }

    fn peek(&self, n: u32) -> usize {
        if n == 0 {
            return 0;
        }
        let n = n as usize;
        let avail = self.bit_pos.min(n);
        let mut acc = 0usize;
        for k in 0..avail {
            let idx = self.bit_pos - 1 - k;
            let bit = ((self.data[idx >> 3] >> (idx & 7)) & 1) as usize;
            acc = (acc << 1) | bit;
        }
        acc << (n - avail)
    }

    fn read(&mut self, n: u32) -> Result<usize, String> {
        let n_usize = n as usize;
        if n_usize > self.bit_pos {
            return Err("Zstd backward bitstream underflow".to_string());
        }
        let val = self.peek(n);
        self.bit_pos -= n_usize;
        Ok(val)
    }

    fn consume(&mut self, n: u32) -> Result<(), String> {
        let n_usize = n as usize;
        if n_usize > self.bit_pos {
            return Err("Zstd backward bitstream underflow".to_string());
        }
        self.bit_pos -= n_usize;
        Ok(())
    }
}

fn zstd_fwd_peek(data: &[u8], bit_pos: usize, n: u32) -> u32 {
    let mut acc = 0u32;
    for k in 0..(n as usize) {
        let idx = bit_pos + k;
        if (idx >> 3) < data.len() {
            let bit = ((data[idx >> 3] >> (idx & 7)) & 1) as u32;
            acc |= bit << k;
        }
    }
    acc
}

fn zstd_build_fse_table(counts: &[i16], accuracy_log: u32) -> Result<ZstdFseTable, String> {
    let table_size = 1usize << accuracy_log;
    let table_mask = table_size - 1;
    let step = (table_size >> 1) + (table_size >> 3) + 3;
    let mut symbols = vec![0u8; table_size];
    let mut next_state = vec![0usize; counts.len()];
    let mut high = table_size;
    let mut total = 0usize;

    for (sym, &cnt) in counts.iter().enumerate() {
        if cnt == -1 {
            if high == 0 {
                return Err("Zstd FSE table overflow".to_string());
            }
            high -= 1;
            symbols[high] = sym as u8;
            next_state[sym] = 1;
            total += 1;
        } else if cnt > 0 {
            next_state[sym] = cnt as usize;
            total += cnt as usize;
        } else if cnt < -1 {
            return Err("invalid negative Zstd FSE count".to_string());
        }
    }
    if total != table_size {
        return Err(format!(
            "Zstd FSE probability sum mismatch: got {total}, expected {table_size}"
        ));
    }

    let mut pos = 0usize;
    for (sym, &cnt) in counts.iter().enumerate() {
        if cnt > 0 {
            for _ in 0..cnt {
                symbols[pos] = sym as u8;
                pos = (pos + step) & table_mask;
                while pos >= high {
                    pos = (pos + step) & table_mask;
                }
            }
        }
    }
    if pos != 0 {
        return Err("Zstd FSE spread did not complete".to_string());
    }

    let mut entries = Vec::with_capacity(table_size);
    for &sym in &symbols {
        let ns = next_state[sym as usize];
        next_state[sym as usize] = ns + 1;
        let high_bit = usize::BITS - 1 - ns.leading_zeros();
        let num_bits = accuracy_log - high_bit;
        let baseline = (ns << num_bits) - table_size;
        entries.push(ZstdFseEntry {
            symbol: sym,
            num_bits: num_bits as u8,
            baseline,
        });
    }
    Ok(ZstdFseTable {
        accuracy_log,
        entries,
    })
}

fn zstd_read_fse_table(
    data: &[u8],
    max_symbol: usize,
    max_accuracy_log: u32,
) -> Result<(ZstdFseTable, usize), String> {
    if data.is_empty() {
        return Err("truncated Zstd FSE table description".to_string());
    }
    let total_bits = data.len() * 8;
    let mut bit_pos = 0usize;
    let accuracy_log = zstd_fwd_peek(data, bit_pos, 4) + 5;
    bit_pos += 4;
    if accuracy_log > max_accuracy_log {
        return Err(format!(
            "Zstd FSE accuracy log {accuracy_log} exceeds {max_accuracy_log}"
        ));
    }
    let mut remaining: i32 = (1 << accuracy_log) + 1;
    let mut threshold: i32 = 1 << accuracy_log;
    let mut bit_count: u32 = accuracy_log + 1;
    let mut counts = vec![0i16; max_symbol + 1];
    let mut sym = 0usize;
    let mut prev_zero = false;

    while remaining > 1 && sym <= max_symbol {
        if bit_pos > total_bits {
            return Err("truncated Zstd FSE table".to_string());
        }
        if prev_zero {
            loop {
                let rep = zstd_fwd_peek(data, bit_pos, 2) as usize;
                bit_pos += 2;
                sym += rep;
                if sym > max_symbol {
                    return Err("Zstd FSE zero-run exceeds max symbol".to_string());
                }
                if rep < 3 {
                    break;
                }
            }
        }
        let max_val = 2 * threshold - 1 - remaining;
        let low = zstd_fwd_peek(data, bit_pos, bit_count - 1) as i32;
        let val = if low < max_val {
            bit_pos += (bit_count - 1) as usize;
            low
        } else {
            let mut full = zstd_fwd_peek(data, bit_pos, bit_count) as i32;
            bit_pos += bit_count as usize;
            if full >= threshold {
                full -= max_val;
            }
            full
        };
        let prob = val - 1;
        if prob == -1 {
            remaining -= 1;
        } else {
            remaining -= prob;
        }
        if remaining < 1 {
            return Err("Zstd FSE probability underflow".to_string());
        }
        counts[sym] = prob as i16;
        sym += 1;
        prev_zero = prob == 0;
        while remaining < threshold && bit_count > 1 {
            bit_count -= 1;
            threshold >>= 1;
        }
    }
    if remaining != 1 {
        return Err("Zstd FSE table probabilities did not sum cleanly".to_string());
    }
    let consumed = bit_pos.div_ceil(8);
    if consumed > data.len() {
        return Err("truncated Zstd FSE table bytes".to_string());
    }
    let table = zstd_build_fse_table(&counts[..sym], accuracy_log)?;
    Ok((table, consumed))
}

fn zstd_rle_fse_table(sym: u8) -> ZstdFseTable {
    ZstdFseTable {
        accuracy_log: 0,
        entries: vec![ZstdFseEntry {
            symbol: sym,
            num_bits: 0,
            baseline: 0,
        }],
    }
}

fn zstd_read_huff_table(data: &[u8]) -> Result<(ZstdHuffTable, usize), String> {
    if data.is_empty() {
        return Err("truncated Zstd Huffman header".to_string());
    }
    let header_byte = data[0] as usize;
    let mut weights = Vec::with_capacity(256);
    let consumed;
    if header_byte >= 128 {
        let num_weights = header_byte - 127;
        let num_bytes = num_weights.div_ceil(2);
        if 1 + num_bytes > data.len() {
            return Err("truncated Zstd direct Huffman weights".to_string());
        }
        for i in 0..num_weights {
            let b = data[1 + (i >> 1)];
            let w = if (i & 1) == 0 { b >> 4 } else { b & 0x0f };
            weights.push(w);
        }
        consumed = 1 + num_bytes;
    } else {
        let comp_size = header_byte;
        if 1 + comp_size > data.len() {
            return Err("truncated Zstd FSE Huffman weights".to_string());
        }
        let fse_slice = &data[1..1 + comp_size];
        let (fse_table, hdr_bytes) = zstd_read_fse_table(fse_slice, 12, 6)?;
        if hdr_bytes >= fse_slice.len() {
            return Err("truncated Zstd Huffman FSE bitstream".to_string());
        }
        let mut br = ZstdRevBits::new(&fse_slice[hdr_bytes..])?;
        let mut s1 = br.read(fse_table.accuracy_log)?;
        let mut s2 = br.read(fse_table.accuracy_log)?;
        loop {
            if weights.len() >= 255 {
                return Err("too many Zstd Huffman weights".to_string());
            }
            let e1 = &fse_table.entries[s1];
            weights.push(e1.symbol);
            if (e1.num_bits as usize) > br.remaining() {
                weights.push(fse_table.entries[s2].symbol);
                break;
            }
            s1 = e1.baseline + br.read(e1.num_bits as u32)?;

            if weights.len() >= 255 {
                return Err("too many Zstd Huffman weights".to_string());
            }
            let e2 = &fse_table.entries[s2];
            weights.push(e2.symbol);
            if (e2.num_bits as usize) > br.remaining() {
                weights.push(fse_table.entries[s1].symbol);
                break;
            }
            s2 = e2.baseline + br.read(e2.num_bits as u32)?;
        }
        consumed = 1 + comp_size;
    }

    let mut weight_sum: u32 = 0;
    for &w in &weights {
        if w > 11 {
            return Err(format!("invalid Zstd Huffman weight {w}"));
        }
        if w > 0 {
            weight_sum += 1u32 << (w - 1);
        }
    }
    if weight_sum == 0 {
        return Err("empty Zstd Huffman weight table".to_string());
    }
    let max_bits = 32 - weight_sum.leading_zeros();
    if max_bits > 11 {
        return Err(format!("Zstd Huffman max_bits {max_bits} exceeds 11"));
    }
    let leftover = (1u32 << max_bits) - weight_sum;
    if leftover == 0 || (leftover & (leftover - 1)) != 0 {
        return Err("invalid Zstd Huffman weight sum".to_string());
    }
    let last_weight = (leftover.trailing_zeros() + 1) as u8;
    weights.push(last_weight);
    if weights.len() > 256 {
        return Err("Zstd Huffman symbol count exceeds 256".to_string());
    }

    let mut rank_count = [0usize; 12];
    for &w in &weights {
        if w > 0 {
            rank_count[w as usize] += 1;
        }
    }
    let mut rank_start = [0usize; 12];
    let mut next_start = 0usize;
    for w in 1..=(max_bits as usize) {
        rank_start[w] = next_start;
        next_start += rank_count[w] << (w - 1);
    }
    let table_size = 1usize << max_bits;
    if next_start != table_size {
        return Err("Zstd Huffman table construction size mismatch".to_string());
    }
    let mut symbols = vec![0u8; table_size];
    let mut num_bits = vec![0u8; table_size];
    for (sym, &w) in weights.iter().enumerate() {
        if w > 0 {
            let wu = w as usize;
            let len = 1usize << (wu - 1);
            let nb = (max_bits + 1 - w as u32) as u8;
            let start = rank_start[wu];
            for i in start..(start + len) {
                symbols[i] = sym as u8;
                num_bits[i] = nb;
            }
            rank_start[wu] = start + len;
        }
    }
    Ok((
        ZstdHuffTable {
            max_bits,
            symbols,
            num_bits,
        },
        consumed,
    ))
}

fn zstd_decode_huff_stream(
    table: &ZstdHuffTable,
    stream: &[u8],
    out: &mut Vec<u8>,
    expected_len: usize,
) -> Result<(), String> {
    let mut br = ZstdRevBits::new(stream)?;
    let start_len = out.len();
    while br.remaining() > 0 {
        if out.len() - start_len >= expected_len {
            return Err("Zstd Huffman stream exceeded regenerated size".to_string());
        }
        let idx = br.peek(table.max_bits);
        let sym = table.symbols[idx];
        let nb = table.num_bits[idx] as u32;
        if nb == 0 {
            return Err("invalid zero-length Zstd Huffman code".to_string());
        }
        br.consume(nb)?;
        out.push(sym);
    }
    if out.len() - start_len != expected_len {
        return Err(format!(
            "Zstd Huffman stream size mismatch: got {}, expected {expected_len}",
            out.len() - start_len
        ));
    }
    Ok(())
}

fn zstd_xxh64(data: &[u8]) -> u64 {
    const P1: u64 = 0x9E37_79B1_85EB_CA87;
    const P2: u64 = 0xC2B2_AE3D_27D4_EB4F;
    const P3: u64 = 0x1656_67B1_9E37_79F9;
    const P4: u64 = 0x85EB_CA77_C2B2_AE63;
    const P5: u64 = 0x27D4_EB2F_1656_67C5;
    let rd64 = |b: &[u8]| -> u64 {
        u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
    };
    let rd32 = |b: &[u8]| -> u64 { u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as u64 };
    let round = |acc: u64, lane: u64| -> u64 {
        acc.wrapping_add(lane.wrapping_mul(P2))
            .rotate_left(31)
            .wrapping_mul(P1)
    };
    let merge = |mut acc: u64, val: u64| -> u64 {
        acc ^= round(0, val);
        acc.wrapping_mul(P1).wrapping_add(P4)
    };

    let mut pos = 0usize;
    let mut h: u64 = if data.len() >= 32 {
        let mut v1 = P1.wrapping_add(P2);
        let mut v2 = P2;
        let mut v3 = 0u64;
        let mut v4 = 0u64.wrapping_sub(P1);
        while pos + 32 <= data.len() {
            v1 = round(v1, rd64(&data[pos..pos + 8]));
            v2 = round(v2, rd64(&data[pos + 8..pos + 16]));
            v3 = round(v3, rd64(&data[pos + 16..pos + 24]));
            v4 = round(v4, rd64(&data[pos + 24..pos + 32]));
            pos += 32;
        }
        let mut acc = v1
            .rotate_left(1)
            .wrapping_add(v2.rotate_left(7))
            .wrapping_add(v3.rotate_left(12))
            .wrapping_add(v4.rotate_left(18));
        acc = merge(acc, v1);
        acc = merge(acc, v2);
        acc = merge(acc, v3);
        merge(acc, v4)
    } else {
        P5
    };

    h = h.wrapping_add(data.len() as u64);
    while pos + 8 <= data.len() {
        let k1 = round(0, rd64(&data[pos..pos + 8]));
        h ^= k1;
        h = h.rotate_left(27).wrapping_mul(P1).wrapping_add(P4);
        pos += 8;
    }
    while pos + 4 <= data.len() {
        h ^= rd32(&data[pos..pos + 4]).wrapping_mul(P1);
        h = h.rotate_left(23).wrapping_mul(P2).wrapping_add(P3);
        pos += 4;
    }
    while pos < data.len() {
        h ^= (data[pos] as u64).wrapping_mul(P5);
        h = h.rotate_left(11).wrapping_mul(P1);
        pos += 1;
    }
    h ^= h >> 33;
    h = h.wrapping_mul(P2);
    h ^= h >> 29;
    h = h.wrapping_mul(P3);
    h ^ (h >> 32)
}

#[derive(Default)]
struct ZstdFrameState {
    huff: Option<ZstdHuffTable>,
    ll: Option<ZstdFseTable>,
    of: Option<ZstdFseTable>,
    ml: Option<ZstdFseTable>,
    rep: [usize; 3],
}

fn zstd_decode_compressed_block(
    block: &[u8],
    state: &mut ZstdFrameState,
    out: &mut Vec<u8>,
    frame_start: usize,
) -> Result<(), String> {
    if block.is_empty() {
        return Err("empty Zstd compressed block".to_string());
    }
    let mut pos = 0usize;
    let b0 = block[pos];
    let lit_type = b0 & 3;
    let size_fmt = (b0 >> 2) & 3;

    // 1. Literals section (RFC 8878 §3.1.1.3.1)
    let literals: Vec<u8> = match lit_type {
        0 | 1 => {
            let regen_size = match size_fmt {
                0 | 2 => {
                    pos += 1;
                    (b0 >> 3) as usize
                }
                1 => {
                    if pos + 2 > block.len() {
                        return Err("truncated Zstd literals header".to_string());
                    }
                    let v = ((b0 as usize) >> 4) | ((block[pos + 1] as usize) << 4);
                    pos += 2;
                    v
                }
                _ => {
                    if pos + 3 > block.len() {
                        return Err("truncated Zstd literals header".to_string());
                    }
                    let v = ((b0 as usize) >> 4)
                        | ((block[pos + 1] as usize) << 4)
                        | ((block[pos + 2] as usize) << 12);
                    pos += 3;
                    v
                }
            };
            if lit_type == 0 {
                if pos + regen_size > block.len() {
                    return Err("truncated Zstd raw literals".to_string());
                }
                let v = block[pos..pos + regen_size].to_vec();
                pos += regen_size;
                v
            } else {
                if pos >= block.len() {
                    return Err("truncated Zstd RLE literal".to_string());
                }
                let byte = block[pos];
                pos += 1;
                vec![byte; regen_size]
            }
        }
        2 | 3 => {
            let (four_streams, regen_size, comp_size) = match size_fmt {
                0 | 1 => {
                    if pos + 3 > block.len() {
                        return Err("truncated Zstd compressed literals header".to_string());
                    }
                    let v = (b0 as u32)
                        | ((block[pos + 1] as u32) << 8)
                        | ((block[pos + 2] as u32) << 16);
                    pos += 3;
                    (
                        size_fmt == 1,
                        ((v >> 4) & 0x3ff) as usize,
                        ((v >> 14) & 0x3ff) as usize,
                    )
                }
                2 => {
                    if pos + 4 > block.len() {
                        return Err("truncated Zstd compressed literals header".to_string());
                    }
                    let v = u32::from_le_bytes([
                        block[pos],
                        block[pos + 1],
                        block[pos + 2],
                        block[pos + 3],
                    ]);
                    pos += 4;
                    (
                        true,
                        ((v >> 4) & 0x3fff) as usize,
                        ((v >> 18) & 0x3fff) as usize,
                    )
                }
                _ => {
                    if pos + 5 > block.len() {
                        return Err("truncated Zstd compressed literals header".to_string());
                    }
                    let v = (block[pos] as u64)
                        | ((block[pos + 1] as u64) << 8)
                        | ((block[pos + 2] as u64) << 16)
                        | ((block[pos + 3] as u64) << 24)
                        | ((block[pos + 4] as u64) << 32);
                    pos += 5;
                    (
                        true,
                        ((v >> 4) & 0x3ffff) as usize,
                        ((v >> 22) & 0x3ffff) as usize,
                    )
                }
            };
            if pos + comp_size > block.len() {
                return Err("truncated Zstd Huffman literals payload".to_string());
            }
            let comp_end = pos + comp_size;
            if lit_type == 2 {
                let (huff, used) = zstd_read_huff_table(&block[pos..comp_end])?;
                state.huff = Some(huff);
                pos += used;
            }
            let huff = state
                .huff
                .as_ref()
                .ok_or_else(|| "Zstd treeless literals without prior Huffman tree".to_string())?;
            let mut lits = Vec::with_capacity(regen_size);
            if !four_streams {
                zstd_decode_huff_stream(huff, &block[pos..comp_end], &mut lits, regen_size)?;
            } else {
                if pos + 6 > comp_end {
                    return Err("truncated Zstd 4-stream Huffman jump table".to_string());
                }
                let s1 = u16::from_le_bytes([block[pos], block[pos + 1]]) as usize;
                let s2 = u16::from_le_bytes([block[pos + 2], block[pos + 3]]) as usize;
                let s3 = u16::from_le_bytes([block[pos + 4], block[pos + 5]]) as usize;
                pos += 6;
                if pos + s1 + s2 + s3 > comp_end {
                    return Err("invalid Zstd 4-stream Huffman jump sizes".to_string());
                }
                let chunk = regen_size.div_ceil(4);
                let s4_start = pos + s1 + s2 + s3;
                let streams = [
                    (&block[pos..pos + s1], chunk),
                    (&block[pos + s1..pos + s1 + s2], chunk),
                    (&block[pos + s1 + s2..s4_start], chunk),
                    (&block[s4_start..comp_end], regen_size - 3 * chunk),
                ];
                for (st, exp) in streams {
                    zstd_decode_huff_stream(huff, st, &mut lits, exp)?;
                }
            }
            pos = comp_end;
            lits
        }
        _ => unreachable!(),
    };

    // 2. Sequences section (RFC 8878 §3.1.1.3.2)
    if pos >= block.len() {
        return Err("truncated Zstd sequences header".to_string());
    }
    let nb0 = block[pos] as usize;
    pos += 1;
    let num_sequences = if nb0 == 0 {
        0
    } else if nb0 < 128 {
        nb0
    } else if nb0 < 255 {
        if pos >= block.len() {
            return Err("truncated Zstd sequence count".to_string());
        }
        let v = ((nb0 - 128) << 8) + block[pos] as usize;
        pos += 1;
        v
    } else {
        if pos + 2 > block.len() {
            return Err("truncated Zstd sequence count".to_string());
        }
        let v = (block[pos] as usize) + ((block[pos + 1] as usize) << 8) + 0x7F00;
        pos += 2;
        v
    };

    if num_sequences == 0 {
        out.extend_from_slice(&literals);
        return Ok(());
    }

    if pos >= block.len() {
        return Err("truncated Zstd symbol compression modes".to_string());
    }
    let modes = block[pos];
    pos += 1;
    if (modes & 3) != 0 {
        return Err("non-zero reserved bits in Zstd sequence modes".to_string());
    }
    let ll_mode = (modes >> 6) & 3;
    let of_mode = (modes >> 4) & 3;
    let ml_mode = (modes >> 2) & 3;

    let decode_mode = |mode: u8,
                       pos: &mut usize,
                       prev: &mut Option<ZstdFseTable>,
                       default_counts: &[i16],
                       default_al: u32,
                       max_sym: usize,
                       max_al: u32|
     -> Result<ZstdFseTable, String> {
        let tbl = match mode {
            0 => zstd_build_fse_table(default_counts, default_al)?,
            1 => {
                if *pos >= block.len() {
                    return Err("truncated Zstd RLE sequence symbol".to_string());
                }
                let sym = block[*pos];
                *pos += 1;
                zstd_rle_fse_table(sym)
            }
            2 => {
                let (t, used) = zstd_read_fse_table(&block[*pos..], max_sym, max_al)?;
                *pos += used;
                t
            }
            3 => prev
                .clone()
                .ok_or_else(|| "Zstd repeat sequence table without prior table".to_string())?,
            _ => unreachable!(),
        };
        *prev = Some(tbl.clone());
        Ok(tbl)
    };

    let ll_tbl = decode_mode(ll_mode, &mut pos, &mut state.ll, &ZSTD_DEFAULT_LL, 6, 35, 9)?;
    let of_tbl = decode_mode(of_mode, &mut pos, &mut state.of, &ZSTD_DEFAULT_OF, 5, 31, 8)?;
    let ml_tbl = decode_mode(ml_mode, &mut pos, &mut state.ml, &ZSTD_DEFAULT_ML, 6, 52, 9)?;

    if pos >= block.len() {
        return Err("truncated Zstd sequence bitstream".to_string());
    }
    let mut br = ZstdRevBits::new(&block[pos..])?;
    let mut ll_state = br.read(ll_tbl.accuracy_log)?;
    let mut of_state = br.read(of_tbl.accuracy_log)?;
    let mut ml_state = br.read(ml_tbl.accuracy_log)?;

    let mut lit_pos = 0usize;
    for seq_idx in 0..num_sequences {
        let of_entry = &of_tbl.entries[of_state];
        let ml_entry = &ml_tbl.entries[ml_state];
        let ll_entry = &ll_tbl.entries[ll_state];

        let of_code = of_entry.symbol as u32;
        let ml_code = ml_entry.symbol as usize;
        let ll_code = ll_entry.symbol as usize;
        if of_code > 31 || ml_code >= ZSTD_ML_BASE.len() || ll_code >= ZSTD_LL_BASE.len() {
            return Err("invalid Zstd sequence code".to_string());
        }

        let of_val = (1usize << of_code) + br.read(of_code)?;
        let ml_val = ZSTD_ML_BASE[ml_code] + br.read(ZSTD_ML_BITS[ml_code])?;
        let ll_val = ZSTD_LL_BASE[ll_code] + br.read(ZSTD_LL_BITS[ll_code])?;

        if seq_idx + 1 < num_sequences {
            ll_state = ll_entry.baseline + br.read(ll_entry.num_bits as u32)?;
            ml_state = ml_entry.baseline + br.read(ml_entry.num_bits as u32)?;
            of_state = of_entry.baseline + br.read(of_entry.num_bits as u32)?;
        }

        let offset = if of_val > 3 {
            let off = of_val - 3;
            state.rep = [off, state.rep[0], state.rep[1]];
            off
        } else if ll_val == 0 {
            match of_val {
                1 => {
                    let off = state.rep[1];
                    state.rep = [off, state.rep[0], state.rep[2]];
                    off
                }
                2 => {
                    let off = state.rep[2];
                    state.rep = [off, state.rep[0], state.rep[1]];
                    off
                }
                3 => {
                    let off = state
                        .rep[0]
                        .checked_sub(1)
                        .filter(|&v| v > 0)
                        .ok_or_else(|| "invalid Zstd repeat offset 0".to_string())?;
                    state.rep = [off, state.rep[0], state.rep[1]];
                    off
                }
                _ => return Err("invalid Zstd offset value".to_string()),
            }
        } else {
            match of_val {
                1 => state.rep[0],
                2 => {
                    let off = state.rep[1];
                    state.rep = [off, state.rep[0], state.rep[2]];
                    off
                }
                3 => {
                    let off = state.rep[2];
                    state.rep = [off, state.rep[0], state.rep[1]];
                    off
                }
                _ => return Err("invalid Zstd offset value".to_string()),
            }
        };

        if lit_pos + ll_val > literals.len() {
            return Err("Zstd literal length exceeds literals section".to_string());
        }
        out.extend_from_slice(&literals[lit_pos..lit_pos + ll_val]);
        lit_pos += ll_val;

        if offset == 0 || offset > out.len() - frame_start {
            return Err(format!("invalid Zstd match offset {offset}"));
        }
        for _ in 0..ml_val {
            let b = out[out.len() - offset];
            out.push(b);
        }
    }

    if lit_pos < literals.len() {
        out.extend_from_slice(&literals[lit_pos..]);
    }
    Ok(())
}

/// Decodes RFC 8878 Zstandard frames containing Raw, RLE, and Compressed (Huffman + FSE) blocks.
pub fn zstd_decompress(input: &[u8]) -> Result<Vec<u8>, String> {
    if input.len() < 4 {
        return Err("invalid Zstandard frame magic".to_string());
    }
    let mut pos = 0usize;
    let mut out = Vec::new();
    let mut decoded_any_frame = false;

    while pos < input.len() {
        if pos + 4 > input.len() {
            return Err("truncated Zstandard frame magic".to_string());
        }
        let magic = u32::from_le_bytes([
            input[pos],
            input[pos + 1],
            input[pos + 2],
            input[pos + 3],
        ]);
        // RFC 8878 §3.1.2 Skippable frames: 0x184D2A50..=0x184D2A5F
        if (0x184D_2A50..=0x184D_2A5F).contains(&magic) {
            if pos + 8 > input.len() {
                return Err("truncated Zstd skippable frame".to_string());
            }
            let skip = u32::from_le_bytes([
                input[pos + 4],
                input[pos + 5],
                input[pos + 6],
                input[pos + 7],
            ]) as usize;
            pos += 8;
            if pos + skip > input.len() {
                return Err("truncated Zstd skippable payload".to_string());
            }
            pos += skip;
            decoded_any_frame = true;
            continue;
        }
        if input[pos..pos + 4] != ZSTD_MAGIC {
            return Err("invalid Zstandard frame magic".to_string());
        }
        pos += 4;
        if pos >= input.len() {
            return Err("truncated Zstd frame header descriptor".to_string());
        }
        let fhd = input[pos];
        pos += 1;
        let fcs_flag = (fhd >> 6) & 0x3;
        let single_segment = ((fhd >> 5) & 0x1) != 0;
        let content_checksum = ((fhd >> 2) & 0x1) != 0;
        let dict_id_flag = fhd & 0x3;

        if !single_segment {
            if pos >= input.len() {
                return Err("truncated Zstd window descriptor".to_string());
            }
            pos += 1;
        }
        let dict_bytes = match dict_id_flag {
            0 => 0,
            1 => 1,
            2 => 2,
            _ => 4,
        };
        pos += dict_bytes;
        let fcs_bytes = match (fcs_flag, single_segment) {
            (0, false) => 0,
            (0, true) => 1,
            (1, _) => 2,
            (2, _) => 4,
            _ => 8,
        };
        if pos + fcs_bytes > input.len() {
            return Err("truncated Zstd frame header".to_string());
        }
        let expected_len: Option<usize> = match fcs_bytes {
            0 => None,
            1 => Some(input[pos] as usize),
            2 => Some(u16::from_le_bytes([input[pos], input[pos + 1]]) as usize + 256),
            4 => Some(u32::from_le_bytes([
                input[pos],
                input[pos + 1],
                input[pos + 2],
                input[pos + 3],
            ]) as usize),
            8 => Some(u64::from_le_bytes([
                input[pos],
                input[pos + 1],
                input[pos + 2],
                input[pos + 3],
                input[pos + 4],
                input[pos + 5],
                input[pos + 6],
                input[pos + 7],
            ]) as usize),
            _ => None,
        };
        pos += fcs_bytes;

        let frame_start = out.len();
        if let Some(exp) = expected_len {
            out.reserve(exp.min(16 * 1024 * 1024));
        }
        let mut state = ZstdFrameState {
            rep: [1, 4, 8],
            ..ZstdFrameState::default()
        };

        loop {
            if pos + 3 > input.len() {
                return Err("truncated Zstd block header".to_string());
            }
            let bh = (input[pos] as u32)
                | ((input[pos + 1] as u32) << 8)
                | ((input[pos + 2] as u32) << 16);
            pos += 3;
            let last = (bh & 1) != 0;
            let block_type = (bh >> 1) & 0x3;
            let block_size = (bh >> 3) as usize;
            match block_type {
                0 => {
                    if pos + block_size > input.len() {
                        return Err("truncated Zstd Raw block".to_string());
                    }
                    out.extend_from_slice(&input[pos..pos + block_size]);
                    pos += block_size;
                }
                1 => {
                    if pos >= input.len() {
                        return Err("truncated Zstd RLE block".to_string());
                    }
                    let byte = input[pos];
                    pos += 1;
                    out.resize(out.len() + block_size, byte);
                }
                2 => {
                    if pos + block_size > input.len() {
                        return Err("truncated Zstd compressed block".to_string());
                    }
                    zstd_decode_compressed_block(
                        &input[pos..pos + block_size],
                        &mut state,
                        &mut out,
                        frame_start,
                    )?;
                    pos += block_size;
                }
                _ => return Err("reserved Zstd block type".to_string()),
            }
            if last {
                break;
            }
        }
        if content_checksum {
            if pos + 4 > input.len() {
                return Err("truncated Zstd content checksum".to_string());
            }
            let expected_sum = u32::from_le_bytes([
                input[pos],
                input[pos + 1],
                input[pos + 2],
                input[pos + 3],
            ]);
            let actual_sum = zstd_xxh64(&out[frame_start..]) as u32;
            if actual_sum != expected_sum {
                return Err(format!(
                    "Zstd XXH64 checksum mismatch: got 0x{actual_sum:08x}, expected 0x{expected_sum:08x}"
                ));
            }
            pos += 4;
        }
        if let Some(exp) = expected_len
            && out.len() - frame_start != exp
        {
            return Err(format!(
                "Zstd content size mismatch: got {}, expected {exp}",
                out.len() - frame_start
            ));
        }
        decoded_any_frame = true;
    }

    if !decoded_any_frame {
        return Err("empty Zstandard input".to_string());
    }
    Ok(out)
}

// ============================================================================
// Snappy Block Compression Codec
// ============================================================================

fn emit_snappy_literal(out: &mut Vec<u8>, lit: &[u8]) {
    if lit.is_empty() {
        return;
    }
    let n = lit.len() - 1;
    if n < 60 {
        out.push((n as u8) << 2);
    } else if n < 256 {
        out.push(60 << 2);
        out.push(n as u8);
    } else if n < 65536 {
        out.push(61 << 2);
        out.extend_from_slice(&(n as u16).to_le_bytes());
    } else {
        out.push(62 << 2);
        out.push((n & 0xff) as u8);
        out.push(((n >> 8) & 0xff) as u8);
        out.push(((n >> 16) & 0xff) as u8);
    }
    out.extend_from_slice(lit);
}

fn emit_snappy_copy(out: &mut Vec<u8>, offset: usize, mut len: usize) {
    while len > 0 {
        if offset < 2048 && (4..=11).contains(&len) {
            out.push((((offset >> 8) as u8) << 5) | (((len - 4) as u8) << 2) | 1);
            out.push((offset & 0xff) as u8);
            break;
        }
        let chunk = len.min(64);
        out.push((((chunk - 1) as u8) << 2) | 2);
        out.extend_from_slice(&(offset as u16).to_le_bytes());
        len -= chunk;
    }
}

/// Compresses bytes using the standard Google Snappy block format.
pub fn snappy_compress(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len() + 16);
    // Uncompressed length varint
    let mut ulen = input.len();
    loop {
        let mut b = (ulen & 0x7f) as u8;
        ulen >>= 7;
        if ulen != 0 {
            b |= 0x80;
        }
        out.push(b);
        if ulen == 0 {
            break;
        }
    }

    let mut table = vec![usize::MAX; 4096];
    let mut anchor = 0usize;
    let mut pos = 0usize;
    let n = input.len();
    while pos + 4 <= n {
        let h = (((input[pos] as usize) << 12)
            ^ ((input[pos + 1] as usize) << 8)
            ^ ((input[pos + 2] as usize) << 4)
            ^ (input[pos + 3] as usize))
            & 0xfff;
        let cand = table[h];
        table[h] = pos;
        if cand != usize::MAX
            && pos > cand
            && pos - cand <= 65_535
            && input[cand..cand + 4] == input[pos..pos + 4]
        {
            emit_snappy_literal(&mut out, &input[anchor..pos]);
            let mut mlen = 4usize;
            while pos + mlen < n && input[cand + mlen] == input[pos + mlen] {
                mlen += 1;
            }
            emit_snappy_copy(&mut out, pos - cand, mlen);
            pos += mlen;
            anchor = pos;
        } else {
            pos += 1;
        }
    }
    if anchor < n {
        emit_snappy_literal(&mut out, &input[anchor..n]);
    }
    out
}

/// Decompresses a standard Google Snappy block.
pub fn snappy_decompress(input: &[u8]) -> Result<Vec<u8>, String> {
    let mut pos = 0usize;
    let mut expected = 0usize;
    let mut shift = 0u32;
    loop {
        if pos >= input.len() {
            return Err("truncated Snappy length varint".to_string());
        }
        let b = input[pos];
        pos += 1;
        expected |= ((b & 0x7f) as usize) << shift;
        if (b & 0x80) == 0 {
            break;
        }
        shift += 7;
        if shift >= 35 {
            return Err("Snappy length varint overflow".to_string());
        }
    }
    let mut out = Vec::with_capacity(expected.min(16 * 1024 * 1024));
    while pos < input.len() {
        let tag = input[pos];
        pos += 1;
        match tag & 0x3 {
            0 => {
                let mut len = (tag >> 2) as usize;
                len = match len {
                    0..=59 => len + 1,
                    60 => {
                        if pos >= input.len() {
                            return Err("truncated Snappy literal length".to_string());
                        }
                        let v = input[pos] as usize + 1;
                        pos += 1;
                        v
                    }
                    61 => {
                        if pos + 2 > input.len() {
                            return Err("truncated Snappy literal length".to_string());
                        }
                        let v = u16::from_le_bytes([input[pos], input[pos + 1]]) as usize + 1;
                        pos += 2;
                        v
                    }
                    62 => {
                        if pos + 3 > input.len() {
                            return Err("truncated Snappy literal length".to_string());
                        }
                        let v = (input[pos] as usize)
                            | ((input[pos + 1] as usize) << 8)
                            | ((input[pos + 2] as usize) << 16);
                        pos += 3;
                        v + 1
                    }
                    _ => {
                        if pos + 4 > input.len() {
                            return Err("truncated Snappy literal length".to_string());
                        }
                        let v = u32::from_le_bytes([
                            input[pos],
                            input[pos + 1],
                            input[pos + 2],
                            input[pos + 3],
                        ]) as usize;
                        pos += 4;
                        v + 1
                    }
                };
                if pos + len > input.len() {
                    return Err("truncated Snappy literal bytes".to_string());
                }
                out.extend_from_slice(&input[pos..pos + len]);
                pos += len;
            }
            1 => {
                if pos >= input.len() {
                    return Err("truncated Snappy copy-1".to_string());
                }
                let len = (((tag >> 2) & 0x7) as usize) + 4;
                let offset = (((tag as usize) & 0xe0) << 3) | (input[pos] as usize);
                pos += 1;
                if offset == 0 || offset > out.len() {
                    return Err("invalid Snappy copy-1 offset".to_string());
                }
                for _ in 0..len {
                    let b = out[out.len() - offset];
                    out.push(b);
                }
            }
            2 => {
                if pos + 2 > input.len() {
                    return Err("truncated Snappy copy-2".to_string());
                }
                let len = ((tag >> 2) as usize) + 1;
                let offset = u16::from_le_bytes([input[pos], input[pos + 1]]) as usize;
                pos += 2;
                if offset == 0 || offset > out.len() {
                    return Err("invalid Snappy copy-2 offset".to_string());
                }
                for _ in 0..len {
                    let b = out[out.len() - offset];
                    out.push(b);
                }
            }
            _ => {
                if pos + 4 > input.len() {
                    return Err("truncated Snappy copy-4".to_string());
                }
                let len = ((tag >> 2) as usize) + 1;
                let offset = u32::from_le_bytes([
                    input[pos],
                    input[pos + 1],
                    input[pos + 2],
                    input[pos + 3],
                ]) as usize;
                pos += 4;
                if offset == 0 || offset > out.len() {
                    return Err("invalid Snappy copy-4 offset".to_string());
                }
                for _ in 0..len {
                    let b = out[out.len() - offset];
                    out.push(b);
                }
            }
        }
    }
    if out.len() != expected {
        return Err(format!(
            "Snappy uncompressed size mismatch: got {}, expected {expected}",
            out.len()
        ));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    #[test]
    fn zstd_decodes_real_compressed_frames_from_node_zlib() {
        let Some(node_ver) = Command::new("node").arg("--version").output().ok() else {
            return;
        };
        if !node_ver.status.success() {
            return;
        }
        // Test empty, short, repetitive, multi-KB JSON (4-stream Huffman + FSE + repeat offsets),
        // multi-block >160 KiB payload (treeless literals + repeat FSE tables), high level,
        // skippable frame + multi-frame concatenation, and XXH64 content checksums.
        let mut big_json = String::new();
        for i in 0..200 {
            big_json.push_str(&format!(
                "{{\"id\":{i},\"service\":\"clarity-edge-{}\",\"region\":\"eu-west-{}\",\"payload\":\"alpha-beta-gamma-delta-{i}\"}}\n",
                i % 7,
                i % 3
            ));
        }
        let mut multi_block = String::new();
        for i in 0..2400 {
            multi_block.push_str(&format!(
                "record#{i:04}: tenant={} score={} notes=The quick brown fox jumps over {}.\n",
                i % 19,
                (i * 37) % 1000,
                i % 13
            ));
        }
        assert!(multi_block.len() > 140_000, "multi_block must exceed 128 KiB Zstd block size");
        let cases: Vec<(&str, Vec<u8>, bool, i32)> = vec![
            ("empty", b"".to_vec(), false, 3),
            ("short", b"hello zstd world".to_vec(), false, 3),
            ("repetitive", b"clarity-formal-verified-".repeat(64), true, 3),
            ("multi_kb_json_huffman_fse", big_json.into_bytes(), true, 3),
            (
                "prose_high_level_checksum",
                b"The quick brown fox jumps over the lazy dog. ".repeat(120),
                true,
                15,
            ),
            ("multi_block_treeless_repeat_fse", multi_block.into_bytes(), true, 9),
        ];

        let mut concat_compressed = Vec::new();
        // Prefix with a valid RFC 8878 §3.1.2 skippable frame (magic 0x184D2A50, 4-byte len, payload)
        concat_compressed.extend_from_slice(&0x184D_2A50u32.to_le_bytes());
        concat_compressed.extend_from_slice(&4u32.to_le_bytes());
        concat_compressed.extend_from_slice(b"SKIP");
        let mut concat_expected = Vec::new();

        for (label, payload, checksum, level) in cases {
            let js = format!(
                "const z=require('node:zlib');const d=require('node:fs').readFileSync(0);process.stdout.write(z.zstdCompressSync(d,{{params:{{[z.constants.ZSTD_c_compressionLevel]:{level},[z.constants.ZSTD_c_checksumFlag]:{}}}}}));",
                if checksum { 1 } else { 0 }
            );
            let mut child = Command::new("node")
                .args(["-e", &js])
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .spawn()
                .expect("spawn node");
            use std::io::Write;
            child.stdin.take().unwrap().write_all(&payload).unwrap();
            let out = child.wait_with_output().expect("wait node");
            assert!(out.status.success(), "node zstdCompressSync failed on {label}");
            let compressed = out.stdout;
            let decoded = zstd_decompress(&compressed)
                .unwrap_or_else(|e| panic!("zstd_decompress failed on {label}: {e}"));
            assert_eq!(decoded, payload, "payload mismatch on {label}");
            if label == "short" || label == "repetitive" {
                concat_compressed.extend_from_slice(&compressed);
                concat_expected.extend_from_slice(&payload);
            }
            if checksum && compressed.len() > 4 {
                let mut corrupted = compressed.clone();
                let last = corrupted.len() - 1;
                corrupted[last] ^= 0xff;
                assert!(
                    zstd_decompress(&corrupted).is_err(),
                    "corrupted XXH64 checksum should be rejected on {label}"
                );
            }
        }
        let concat_decoded = zstd_decompress(&concat_compressed)
            .expect("skippable + multi-frame Zstd stream should decode cleanly");
        assert_eq!(concat_decoded, concat_expected);
    }
}
