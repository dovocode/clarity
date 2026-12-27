//! Pure-Rust, zero-dependency, `#![forbid(unsafe_code)]` RFC 8446 TLS 1.3 stack (`clarity:tls`):
//! - HKDF-SHA256 and HKDF-SHA384 (RFC 5869) + TLS 1.3 `HKDF-Expand-Label`
//! - X25519 Elliptic Curve Diffie-Hellman (RFC 7748) over `GF(2^255 - 19)`
//! - ChaCha20-Poly1305 AEAD (RFC 8439)
//! - SHA-512 (FIPS 180-4) + Ed25519 digital signatures (RFC 8032)
//! - RFC 8446 TLS 1.3 client & server handshake and record layer with
//!   `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`, and `TLS_CHACHA20_POLY1305_SHA256`
//! - Server and mutual-TLS client authentication through the X.509 chain verifier in `x509.rs`
//! - HTTPS/1.1 client and router-backed server

use std::collections::BTreeMap;
use std::hash::{BuildHasher, RandomState};
use std::io::{Read, Write};
use std::net::{IpAddr, Shutdown, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicI64, AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::lsp::json::JsonValue;
use crate::std_pkgs::json::format_json;
use crate::std_pkgs::x509::{
    Aes128Gcm, Aes256Gcm, CertKey, CertSpec, HashAlg, SigAlg, Spki, X509Cert, hmac_sha384_bytes,
    load_root_cas, load_system_root_cas, mint_x509_v3_ed25519, p256_ecdh, p256_public_key,
    parse_pem_certs, parse_pem_private_key, parse_root_cas, sha384_bytes, verify_x509_chain,
    verify_x509_client_chain,
};
pub use crate::std_pkgs::x509::{
    aes128_gcm_open_b64, aes128_gcm_seal_b64, aes256_gcm_open_b64, aes256_gcm_seal_b64,
    check_revocation_json,
};
use crate::std_pkgs::{
    base64_decode, base64_encode, hex_decode, hex_encode, hmac_sha256_bytes, sha256_bytes,
};

// ============================================================================
// Cryptographic Randomness (OS `/dev/urandom` fallback to BLAKE3-counter CSPRNG)
// ============================================================================

static ENTROPY_COUNTER: AtomicU64 = AtomicU64::new(1);

pub fn random_bytes(len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    if let Ok(mut f) = std::fs::File::open("/dev/urandom")
        && f.read_exact(&mut out).is_ok()
    {
        return out;
    }
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let pid = std::process::id() as u64;
    let mut filled = 0usize;
    while filled < len {
        let ctr = ENTROPY_COUNTER.fetch_add(1, Ordering::Relaxed);
        let mut seed = Vec::with_capacity(32);
        seed.extend_from_slice(&now.to_le_bytes());
        seed.extend_from_slice(&pid.to_le_bytes());
        seed.extend_from_slice(&ctr.to_le_bytes());
        // The standard library seeds each thread's hasher keys from the operating system.
        for lane in 0..4u8 {
            seed.extend_from_slice(&RandomState::new().hash_one(lane).to_le_bytes());
        }
        let block = sha256_bytes(&seed);
        let take = (len - filled).min(32);
        out[filled..filled + take].copy_from_slice(&block[..take]);
        filled += take;
    }
    out
}

pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

// ============================================================================
// HKDF (RFC 5869) + TLS 1.3 Key Schedule (RFC 8446 §7.1) over SHA-256 or SHA-384
// ============================================================================

/// The hash of a TLS 1.3 cipher suite. It sizes every secret in the connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TranscriptHash {
    Sha256,
    Sha384,
}

impl TranscriptHash {
    pub fn output_len(self) -> usize {
        match self {
            TranscriptHash::Sha256 => 32,
            TranscriptHash::Sha384 => 48,
        }
    }

    pub fn digest(self, msg: &[u8]) -> Vec<u8> {
        match self {
            TranscriptHash::Sha256 => sha256_bytes(msg).to_vec(),
            TranscriptHash::Sha384 => sha384_bytes(msg).to_vec(),
        }
    }

    fn hmac(self, key: &[u8], msg: &[u8]) -> Vec<u8> {
        match self {
            TranscriptHash::Sha256 => hmac_sha256_bytes(key, msg).to_vec(),
            TranscriptHash::Sha384 => hmac_sha384_bytes(key, msg).to_vec(),
        }
    }

    /// HMAC pads short keys with zeros, so an empty salt already means a salt of zeros.
    fn extract(self, salt: &[u8], ikm: &[u8]) -> Vec<u8> {
        self.hmac(salt, ikm)
    }

    fn expand(self, prk: &[u8], info: &[u8], len: usize) -> Result<Vec<u8>, String> {
        if len > 255 * self.output_len() {
            return Err("HKDF output length exceeds RFC 5869 maximum".to_string());
        }
        let mut out = Vec::with_capacity(len + self.output_len());
        let mut block: Vec<u8> = Vec::new();
        let mut counter = 1u8;
        while out.len() < len {
            block.extend_from_slice(info);
            block.push(counter);
            block = self.hmac(prk, &block);
            out.extend_from_slice(&block);
            counter = counter.wrapping_add(1);
        }
        out.truncate(len);
        Ok(out)
    }

    fn expand_label(self, secret: &[u8], label: &[u8], context: &[u8], len: usize) -> Vec<u8> {
        let mut hkdf_label = (len as u16).to_be_bytes().to_vec();
        hkdf_label.push(6 + label.len() as u8);
        hkdf_label.extend_from_slice(b"tls13 ");
        hkdf_label.extend_from_slice(label);
        hkdf_label.push(context.len() as u8);
        hkdf_label.extend_from_slice(context);
        self.expand(secret, &hkdf_label, len).unwrap_or_default()
    }

    fn derive_secret(self, secret: &[u8], label: &[u8], transcript_hash: &[u8]) -> Vec<u8> {
        self.expand_label(secret, label, transcript_hash, self.output_len())
    }
}

pub fn hkdf_extract(salt: &[u8], ikm: &[u8]) -> [u8; 32] {
    hmac_sha256_bytes(salt, ikm)
}

pub fn hkdf_expand(prk: &[u8], info: &[u8], len: usize) -> Result<Vec<u8>, String> {
    TranscriptHash::Sha256.expand(prk, info, len)
}

pub fn hkdf_expand_label(
    secret: &[u8; 32],
    label: &[u8],
    context: &[u8],
    len: usize,
) -> Vec<u8> {
    TranscriptHash::Sha256.expand_label(secret, label, context, len)
}

pub fn hkdf_extract_sha384(salt: &[u8], ikm: &[u8]) -> [u8; 48] {
    hmac_sha384_bytes(salt, ikm)
}

pub fn hkdf_expand_sha384(prk: &[u8], info: &[u8], len: usize) -> Result<Vec<u8>, String> {
    TranscriptHash::Sha384.expand(prk, info, len)
}

pub fn hkdf_expand_label_sha384(
    secret: &[u8; 48],
    label: &[u8],
    context: &[u8],
    len: usize,
) -> Vec<u8> {
    TranscriptHash::Sha384.expand_label(secret, label, context, len)
}

// ============================================================================
// GF(2^255 - 19) Field Arithmetic (shared by X25519 and Ed25519)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Fe([i64; 16]);

const FE_ZERO: Fe = Fe([0; 16]);
const FE_ONE: Fe = Fe([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
const FE_121665: Fe = Fe([0xdb41, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
// Ed25519 twisted Edwards curve constant d = -121665/121666 mod p
const FE_D: Fe = Fe([
    0x78a3, 0x1359, 0x4dca, 0x75eb, 0xd8ab, 0x4141, 0x0a4d, 0x0070, 0xe898, 0x7779, 0x4079,
    0x8cc7, 0xfe73, 0x2b6f, 0x6cee, 0x5203,
]);
const FE_2D: Fe = Fe([
    0xf159, 0x26b2, 0x9b94, 0xebd6, 0xb156, 0x8283, 0x149a, 0x00e0, 0xd130, 0xeef3, 0x80f2,
    0x198e, 0xfce7, 0x56df, 0xd9dc, 0x2406,
]);
// sqrt(-1) mod p = 2^((p-1)/4) mod p
const FE_I: Fe = Fe([
    0xa0b0, 0x4a0e, 0x1b27, 0xc4ee, 0xe478, 0xad2f, 0x1806, 0x2f43, 0xd7a7, 0x3dfb, 0x0099,
    0x2b4d, 0xdf0b, 0x4fc1, 0x2480, 0x2b83,
]);

impl Fe {
    fn from_bytes(b: &[u8; 32]) -> Self {
        let mut o = [0i64; 16];
        for i in 0..16 {
            o[i] = (b[2 * i] as i64) | ((b[2 * i + 1] as i64) << 8);
        }
        o[15] &= 0x7fff;
        Fe(o)
    }

    fn carry(&mut self) {
        for i in 0..16 {
            let c = self.0[i] >> 16;
            self.0[i] -= c << 16;
            if i < 15 {
                self.0[i + 1] += c;
            } else {
                self.0[0] += c * 38;
            }
        }
    }

    fn add(self, other: Self) -> Self {
        let mut o = [0i64; 16];
        for i in 0..16 {
            o[i] = self.0[i] + other.0[i];
        }
        Fe(o)
    }

    fn sub(self, other: Self) -> Self {
        let mut o = [0i64; 16];
        for i in 0..16 {
            o[i] = self.0[i] - other.0[i];
        }
        Fe(o)
    }

    fn neg(self) -> Self {
        FE_ZERO.sub(self)
    }

    fn mul(self, other: Self) -> Self {
        let mut t = [0i64; 31];
        for i in 0..16 {
            for j in 0..16 {
                t[i + j] += self.0[i] * other.0[j];
            }
        }
        for i in 0..15 {
            t[i] += 38 * t[i + 16];
        }
        let mut out = Fe([0; 16]);
        out.0.copy_from_slice(&t[..16]);
        out.carry();
        out.carry();
        out
    }

    fn sq(self) -> Self {
        self.mul(self)
    }

    fn inv(self) -> Self {
        let mut c = self;
        for a in (0..=253).rev() {
            c = c.sq();
            if a != 2 && a != 4 {
                c = c.mul(self);
            }
        }
        c
    }

    fn pow2523(self) -> Self {
        let mut c = self;
        for a in (0..=250).rev() {
            c = c.sq();
            if a != 1 {
                c = c.mul(self);
            }
        }
        c
    }

    fn cswap(a: &mut Fe, b: &mut Fe, bit: u8) {
        let mask = -(bit as i64);
        for i in 0..16 {
            let t = mask & (a.0[i] ^ b.0[i]);
            a.0[i] ^= t;
            b.0[i] ^= t;
        }
    }

    fn to_bytes(mut self) -> [u8; 32] {
        self.carry();
        self.carry();
        self.carry();
        let mut m = [0i64; 16];
        for _ in 0..2 {
            m[0] = self.0[0] - 0xffed;
            for i in 1..15 {
                m[i] = self.0[i] - 0xffff - ((m[i - 1] >> 16) & 1);
                m[i - 1] &= 0xffff;
            }
            m[15] = self.0[15] - 0x7fff - ((m[14] >> 16) & 1);
            let b = (m[15] >> 16) & 1;
            m[14] &= 0xffff;
            let mut m_fe = Fe(m);
            Fe::cswap(&mut self, &mut m_fe, (1 - b) as u8);
        }
        let mut out = [0u8; 32];
        for i in 0..16 {
            out[2 * i] = (self.0[i] & 0xff) as u8;
            out[2 * i + 1] = ((self.0[i] >> 8) & 0xff) as u8;
        }
        out
    }

    fn is_negative(self) -> bool {
        (self.to_bytes()[0] & 1) == 1
    }
}

// ============================================================================
// X25519 Elliptic Curve Diffie-Hellman (RFC 7748)
// ============================================================================

pub fn x25519(scalar: &[u8; 32], u_coord: &[u8; 32]) -> [u8; 32] {
    let mut k = *scalar;
    k[0] &= 248;
    k[31] &= 127;
    k[31] |= 64;

    let x1 = Fe::from_bytes(u_coord);
    let mut x2 = FE_ONE;
    let mut z2 = FE_ZERO;
    let mut x3 = x1;
    let mut z3 = FE_ONE;
    let mut swap = 0u8;

    for t in (0..255).rev() {
        let kt = (k[t >> 3] >> (t & 7)) & 1;
        swap ^= kt;
        Fe::cswap(&mut x2, &mut x3, swap);
        Fe::cswap(&mut z2, &mut z3, swap);
        swap = kt;

        let a = x2.add(z2);
        let aa = a.sq();
        let b = x2.sub(z2);
        let bb = b.sq();
        let e = aa.sub(bb);
        let c = x3.add(z3);
        let d = x3.sub(z3);
        let da = d.mul(a);
        let cb = c.mul(b);
        x3 = da.add(cb).sq();
        z3 = x1.mul(da.sub(cb).sq());
        x2 = aa.mul(bb);
        z2 = e.mul(aa.add(FE_121665.mul(e)));
    }
    Fe::cswap(&mut x2, &mut x3, swap);
    Fe::cswap(&mut z2, &mut z3, swap);
    x2.mul(z2.inv()).to_bytes()
}

pub fn x25519_public_key(secret: &[u8; 32]) -> [u8; 32] {
    let mut base = [0u8; 32];
    base[0] = 9;
    x25519(secret, &base)
}

pub fn x25519_keypair_json() -> String {
    let raw = random_bytes(32);
    let mut sk = [0u8; 32];
    sk.copy_from_slice(&raw);
    let pk = x25519_public_key(&sk);
    format_json(&JsonValue::Object(vec![
        ("secretHex".to_string(), JsonValue::String(hex_encode(&sk))),
        ("publicHex".to_string(), JsonValue::String(hex_encode(&pk))),
    ]))
}

pub fn x25519_shared_hex(secret_hex: &str, peer_public_hex: &str) -> Result<String, String> {
    let sk_v = hex_decode(secret_hex)?;
    let pk_v = hex_decode(peer_public_hex)?;
    if sk_v.len() != 32 || pk_v.len() != 32 {
        return Err("X25519 keys must be 32 bytes (64 hex chars)".to_string());
    }
    let mut sk = [0u8; 32];
    let mut pk = [0u8; 32];
    sk.copy_from_slice(&sk_v);
    pk.copy_from_slice(&pk_v);
    let shared = x25519(&sk, &pk);
    if shared.iter().all(|&b| b == 0) {
        return Err("X25519 low-order point produced all-zero shared secret".to_string());
    }
    Ok(hex_encode(&shared))
}

// ============================================================================
// ChaCha20-Poly1305 AEAD (RFC 8439)
// ============================================================================

#[inline]
fn quarter_round(st: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    st[a] = st[a].wrapping_add(st[b]);
    st[d] ^= st[a];
    st[d] = st[d].rotate_left(16);
    st[c] = st[c].wrapping_add(st[d]);
    st[b] ^= st[c];
    st[b] = st[b].rotate_left(12);
    st[a] = st[a].wrapping_add(st[b]);
    st[d] ^= st[a];
    st[d] = st[d].rotate_left(8);
    st[c] = st[c].wrapping_add(st[d]);
    st[b] ^= st[c];
    st[b] = st[b].rotate_left(7);
}

pub fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let mut st = [0u32; 16];
    st[0] = 0x6170_7865;
    st[1] = 0x3320_646e;
    st[2] = 0x7962_2d32;
    st[3] = 0x6b20_6574;
    for i in 0..8 {
        st[4 + i] = u32::from_le_bytes([
            key[4 * i],
            key[4 * i + 1],
            key[4 * i + 2],
            key[4 * i + 3],
        ]);
    }
    st[12] = counter;
    for i in 0..3 {
        st[13 + i] = u32::from_le_bytes([
            nonce[4 * i],
            nonce[4 * i + 1],
            nonce[4 * i + 2],
            nonce[4 * i + 3],
        ]);
    }
    let init = st;
    for _ in 0..10 {
        quarter_round(&mut st, 0, 4, 8, 12);
        quarter_round(&mut st, 1, 5, 9, 13);
        quarter_round(&mut st, 2, 6, 10, 14);
        quarter_round(&mut st, 3, 7, 11, 15);
        quarter_round(&mut st, 0, 5, 10, 15);
        quarter_round(&mut st, 1, 6, 11, 12);
        quarter_round(&mut st, 2, 7, 8, 13);
        quarter_round(&mut st, 3, 4, 9, 14);
    }
    let mut out = [0u8; 64];
    for i in 0..16 {
        let w = st[i].wrapping_add(init[i]);
        out[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    out
}

pub fn chacha20_xor(key: &[u8; 32], counter: u32, nonce: &[u8; 12], input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len());
    let mut ctr = counter;
    for chunk in input.chunks(64) {
        let ks = chacha20_block(key, ctr, nonce);
        for (i, &b) in chunk.iter().enumerate() {
            out.push(b ^ ks[i]);
        }
        ctr = ctr.wrapping_add(1);
    }
    out
}

/// Pure-Rust RFC 8439 Poly1305 authenticator using exact 5x26-bit limbs over `2^130 - 5`.
pub fn poly1305_mac(otk: &[u8; 32], msg: &[u8]) -> [u8; 16] {
    let t0 = u32::from_le_bytes([otk[0], otk[1], otk[2], otk[3]]) & 0x0fff_ffff;
    let t1 = u32::from_le_bytes([otk[4], otk[5], otk[6], otk[7]]) & 0x0fff_fffc;
    let t2 = u32::from_le_bytes([otk[8], otk[9], otk[10], otk[11]]) & 0x0fff_fffc;
    let t3 = u32::from_le_bytes([otk[12], otk[13], otk[14], otk[15]]) & 0x0fff_fffc;

    let r0 = (t0 & 0x03ff_ffff) as u64;
    let r1 = (((t0 >> 26) | (t1 << 6)) & 0x03ff_ffff) as u64;
    let r2 = (((t1 >> 20) | (t2 << 12)) & 0x03ff_ffff) as u64;
    let r3 = (((t2 >> 14) | (t3 << 18)) & 0x03ff_ffff) as u64;
    let r4 = (t3 >> 8) as u64;

    let s1 = r1 * 5;
    let s2 = r2 * 5;
    let s3 = r3 * 5;
    let s4 = r4 * 5;

    let mut h0: u64 = 0;
    let mut h1: u64 = 0;
    let mut h2: u64 = 0;
    let mut h3: u64 = 0;
    let mut h4: u64 = 0;

    for chunk in msg.chunks(16) {
        let mut blk = [0u8; 17];
        blk[..chunk.len()].copy_from_slice(chunk);
        blk[chunk.len()] = 1;

        let b0 = u32::from_le_bytes([blk[0], blk[1], blk[2], blk[3]]) as u64;
        let b1 = u32::from_le_bytes([blk[4], blk[5], blk[6], blk[7]]) as u64;
        let b2 = u32::from_le_bytes([blk[8], blk[9], blk[10], blk[11]]) as u64;
        let b3 = u32::from_le_bytes([blk[12], blk[13], blk[14], blk[15]]) as u64;
        let hi = blk[16] as u64;

        h0 += b0 & 0x03ff_ffff;
        h1 += ((b0 >> 26) | (b1 << 6)) & 0x03ff_ffff;
        h2 += ((b1 >> 20) | (b2 << 12)) & 0x03ff_ffff;
        h3 += ((b2 >> 14) | (b3 << 18)) & 0x03ff_ffff;
        h4 += (b3 >> 8) | (hi << 24);

        let d0 = h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1;
        let mut d1 = h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2;
        let mut d2 = h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3;
        let mut d3 = h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4;
        let mut d4 = h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0;

        let mut c = d0 >> 26;
        h0 = d0 & 0x03ff_ffff;
        d1 += c;
        c = d1 >> 26;
        h1 = d1 & 0x03ff_ffff;
        d2 += c;
        c = d2 >> 26;
        h2 = d2 & 0x03ff_ffff;
        d3 += c;
        c = d3 >> 26;
        h3 = d3 & 0x03ff_ffff;
        d4 += c;
        c = d4 >> 26;
        h4 = d4 & 0x03ff_ffff;
        h0 += c * 5;
        c = h0 >> 26;
        h0 &= 0x03ff_ffff;
        h1 += c;
    }

    let mut c = h1 >> 26;
    h1 &= 0x03ff_ffff;
    h2 += c;
    c = h2 >> 26;
    h2 &= 0x03ff_ffff;
    h3 += c;
    c = h3 >> 26;
    h3 &= 0x03ff_ffff;
    h4 += c;
    c = h4 >> 26;
    h4 &= 0x03ff_ffff;
    h0 += c * 5;
    c = h0 >> 26;
    h0 &= 0x03ff_ffff;
    h1 += c;

    // Compute h - p = h + 5 - 2^130
    let mut g0 = h0 + 5;
    c = g0 >> 26;
    g0 &= 0x03ff_ffff;
    let mut g1 = h1 + c;
    c = g1 >> 26;
    g1 &= 0x03ff_ffff;
    let mut g2 = h2 + c;
    c = g2 >> 26;
    g2 &= 0x03ff_ffff;
    let mut g3 = h3 + c;
    c = g3 >> 26;
    g3 &= 0x03ff_ffff;
    let g4 = h4 + c;
    let mask = if g4 >= (1u64 << 26) { u64::MAX } else { 0 };
    let nmask = !mask;
    h0 = (h0 & nmask) | (g0 & mask);
    h1 = (h1 & nmask) | (g1 & mask);
    h2 = (h2 & nmask) | (g2 & mask);
    h3 = (h3 & nmask) | (g3 & mask);
    h4 = (h4 & nmask) | ((g4 & 0x03ff_ffff) & mask);

    let f0 = ((h0 | (h1 << 26)) & 0xffff_ffff)
        + u32::from_le_bytes([otk[16], otk[17], otk[18], otk[19]]) as u64;
    let f1 = (((h1 >> 6) | (h2 << 20)) & 0xffff_ffff)
        + u32::from_le_bytes([otk[20], otk[21], otk[22], otk[23]]) as u64
        + (f0 >> 32);
    let f2 = (((h2 >> 12) | (h3 << 14)) & 0xffff_ffff)
        + u32::from_le_bytes([otk[24], otk[25], otk[26], otk[27]]) as u64
        + (f1 >> 32);
    let f3 = (((h3 >> 18) | (h4 << 8)) & 0xffff_ffff)
        + u32::from_le_bytes([otk[28], otk[29], otk[30], otk[31]]) as u64
        + (f2 >> 32);

    let mut tag = [0u8; 16];
    tag[0..4].copy_from_slice(&(f0 as u32).to_le_bytes());
    tag[4..8].copy_from_slice(&(f1 as u32).to_le_bytes());
    tag[8..12].copy_from_slice(&(f2 as u32).to_le_bytes());
    tag[12..16].copy_from_slice(&(f3 as u32).to_le_bytes());
    tag
}

fn poly1305_aead_input(aad: &[u8], ciphertext: &[u8]) -> Vec<u8> {
    let aad_pad = (16 - (aad.len() % 16)) % 16;
    let ct_pad = (16 - (ciphertext.len() % 16)) % 16;
    let mut mac_data =
        Vec::with_capacity(aad.len() + aad_pad + ciphertext.len() + ct_pad + 16);
    mac_data.extend_from_slice(aad);
    mac_data.resize(mac_data.len() + aad_pad, 0);
    mac_data.extend_from_slice(ciphertext);
    mac_data.resize(mac_data.len() + ct_pad, 0);
    mac_data.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    mac_data.extend_from_slice(&(ciphertext.len() as u64).to_le_bytes());
    mac_data
}

pub fn chacha20_poly1305_seal(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
) -> Vec<u8> {
    let poly_block = chacha20_block(key, 0, nonce);
    let mut otk = [0u8; 32];
    otk.copy_from_slice(&poly_block[..32]);
    let mut ciphertext = chacha20_xor(key, 1, nonce, plaintext);
    let mac_in = poly1305_aead_input(aad, &ciphertext);
    let tag = poly1305_mac(&otk, &mac_in);
    ciphertext.extend_from_slice(&tag);
    ciphertext
}

pub fn chacha20_poly1305_open(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext_and_tag: &[u8],
) -> Result<Vec<u8>, String> {
    if ciphertext_and_tag.len() < 16 {
        return Err("ChaCha20-Poly1305 ciphertext shorter than 16-byte tag".to_string());
    }
    let split = ciphertext_and_tag.len() - 16;
    let ct = &ciphertext_and_tag[..split];
    let tag = &ciphertext_and_tag[split..];
    let poly_block = chacha20_block(key, 0, nonce);
    let mut otk = [0u8; 32];
    otk.copy_from_slice(&poly_block[..32]);
    let mac_in = poly1305_aead_input(aad, ct);
    let expected = poly1305_mac(&otk, &mac_in);
    if !ct_eq(&expected, tag) {
        return Err("ChaCha20-Poly1305 authentication tag mismatch".to_string());
    }
    Ok(chacha20_xor(key, 1, nonce, ct))
}

pub fn chacha20_seal_b64(
    key_hex: &str,
    nonce_hex: &str,
    aad: &str,
    plaintext: &str,
) -> Result<String, String> {
    let kv = hex_decode(key_hex)?;
    let nv = hex_decode(nonce_hex)?;
    if kv.len() != 32 || nv.len() != 12 {
        return Err("ChaCha20-Poly1305 requires 32-byte key and 12-byte nonce".to_string());
    }
    let mut key = [0u8; 32];
    let mut nonce = [0u8; 12];
    key.copy_from_slice(&kv);
    nonce.copy_from_slice(&nv);
    Ok(base64_encode(&chacha20_poly1305_seal(
        &key,
        &nonce,
        aad.as_bytes(),
        plaintext.as_bytes(),
    )))
}

pub fn chacha20_open_b64(
    key_hex: &str,
    nonce_hex: &str,
    aad: &str,
    ciphertext_b64: &str,
) -> Result<String, String> {
    let kv = hex_decode(key_hex)?;
    let nv = hex_decode(nonce_hex)?;
    if kv.len() != 32 || nv.len() != 12 {
        return Err("ChaCha20-Poly1305 requires 32-byte key and 12-byte nonce".to_string());
    }
    let mut key = [0u8; 32];
    let mut nonce = [0u8; 12];
    key.copy_from_slice(&kv);
    nonce.copy_from_slice(&nv);
    let ct = base64_decode(ciphertext_b64)?;
    let pt = chacha20_poly1305_open(&key, &nonce, aad.as_bytes(), &ct)?;
    String::from_utf8(pt).map_err(|e| format!("decrypted plaintext is not valid UTF-8: {e}"))
}

// ============================================================================
// Pure-Rust FIPS 180-4 SHA-512 + RFC 8032 Ed25519 (for TLS 1.3 CertificateVerify)
// ============================================================================

pub fn sha512_bytes(input: &[u8]) -> [u8; 64] {
    const SHA512_IV: [u64; 8] = [
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
        0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
    ];
    sha512_core(SHA512_IV, input)
}

/// The SHA-512 compression loop with a caller-supplied initial state (shared with SHA-384).
pub fn sha512_core(mut h: [u64; 8], input: &[u8]) -> [u8; 64] {
    const K: [u64; 80] = [
        0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
        0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
        0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
        0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
        0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
        0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
        0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
        0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
        0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
        0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
        0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
        0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
        0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
        0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
        0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
        0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
        0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
        0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
        0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
        0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
    ];
    let mut msg = input.to_vec();
    let bit_len = (input.len() as u128) * 8;
    msg.push(0x80);
    while (msg.len() % 128) != 112 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(128) {
        let mut w = [0u64; 80];
        for i in 0..16 {
            w[i] = u64::from_be_bytes([
                chunk[i * 8],
                chunk[i * 8 + 1],
                chunk[i * 8 + 2],
                chunk[i * 8 + 3],
                chunk[i * 8 + 4],
                chunk[i * 8 + 5],
                chunk[i * 8 + 6],
                chunk[i * 8 + 7],
            ]);
        }
        for i in 16..80 {
            let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
            let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..80 {
            let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 64];
    for (i, &word) in h.iter().enumerate() {
        out[i * 8..i * 8 + 8].copy_from_slice(&word.to_be_bytes());
    }
    out
}

#[derive(Clone, Copy)]
struct EdPoint {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

const ED_BASE_X: Fe = Fe([
    0xd51a, 0x8f25, 0x2d60, 0xc956, 0xa7b2, 0x9525, 0xc760, 0x692c, 0xdc5c, 0xfdd6, 0xe231,
    0xc0a4, 0x53fe, 0xcd6e, 0x36d3, 0x2169,
]);
const ED_BASE_Y: Fe = Fe([
    0x6658, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666,
    0x6666, 0x6666, 0x6666, 0x6666, 0x6666,
]);

impl EdPoint {
    fn identity() -> Self {
        Self {
            x: FE_ZERO,
            y: FE_ONE,
            z: FE_ONE,
            t: FE_ZERO,
        }
    }

    fn basepoint() -> Self {
        Self {
            x: ED_BASE_X,
            y: ED_BASE_Y,
            z: FE_ONE,
            t: ED_BASE_X.mul(ED_BASE_Y),
        }
    }

    fn add(self, q: Self) -> Self {
        let a = self.y.sub(self.x).mul(q.y.sub(q.x));
        let b = self.y.add(self.x).mul(q.y.add(q.x));
        let c = self.t.mul(FE_2D).mul(q.t);
        let d = self.z.add(self.z).mul(q.z);
        let e = b.sub(a);
        let f = d.sub(c);
        let g = d.add(c);
        let h = b.add(a);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    fn scalar_mul(self, s: &[u8; 32]) -> Self {
        let mut r = Self::identity();
        let mut p = self;
        for byte in s {
            for bit in 0..8 {
                if (byte >> bit) & 1 == 1 {
                    r = r.add(p);
                }
                p = p.add(p);
            }
        }
        r
    }

    fn compress(self) -> [u8; 32] {
        let zi = self.z.inv();
        let x = self.x.mul(zi);
        let y = self.y.mul(zi);
        let mut out = y.to_bytes();
        if x.is_negative() {
            out[31] |= 0x80;
        }
        out
    }

    fn decompress(bytes: &[u8; 32]) -> Option<Self> {
        let sign = (bytes[31] >> 7) != 0;
        let y = Fe::from_bytes(bytes);
        let mut canonical = *bytes;
        canonical[31] &= 0x7f;
        if y.to_bytes() != canonical {
            return None;
        }
        let y2 = y.sq();
        let u = y2.sub(FE_ONE);
        let v = FE_D.mul(y2).add(FE_ONE);
        let v3 = v.sq().mul(v);
        let v7 = v3.sq().mul(v);
        let mut x = u.mul(v3).mul(u.mul(v7).pow2523());
        let vx2 = v.mul(x.sq());
        if vx2.sub(u).to_bytes() != [0u8; 32] {
            if vx2.add(u).to_bytes() != [0u8; 32] {
                return None;
            }
            x = x.mul(FE_I);
        }
        // RFC 8032 §5.1.3 step 4: x = 0 has no negative form.
        if sign && x.to_bytes() == [0u8; 32] {
            return None;
        }
        if x.is_negative() != sign {
            x = x.neg();
        }
        Some(Self {
            x,
            y,
            z: FE_ONE,
            t: x.mul(y),
        })
    }
}

// Scalar reduction modulo Ed25519 group order L = 2^252 + 27742317777372353535851937790883648493
fn ed_mod_l(x: &[u8; 64]) -> [u8; 32] {
    const L: [i64; 32] = [
        0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde,
        0x14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10,
    ];
    let mut r = [0i64; 64];
    for i in 0..64 {
        r[i] = x[i] as i64;
    }
    for i in (32..64).rev() {
        let mut carry = 0i64;
        for j in (i - 32)..(i - 12) {
            r[j] += carry - 16 * r[i] * L[j - (i - 32)];
            carry = (r[j] + 128) >> 8;
            r[j] -= carry << 8;
        }
        r[i - 12] += carry;
        r[i] = 0;
    }
    let mut carry = 0i64;
    for j in 0..32 {
        r[j] += carry - (r[31] >> 4) * L[j];
        carry = r[j] >> 8;
        r[j] &= 255;
    }
    for j in 0..32 {
        r[j] -= carry * L[j];
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        if i < 31 {
            r[i + 1] += r[i] >> 8;
        }
        out[i] = (r[i] & 255) as u8;
    }
    out
}

pub fn ed25519_public_key(seed: &[u8; 32]) -> [u8; 32] {
    let h = sha512_bytes(seed);
    let mut a = [0u8; 32];
    a.copy_from_slice(&h[..32]);
    a[0] &= 248;
    a[31] &= 63;
    a[31] |= 64;
    EdPoint::basepoint().scalar_mul(&a).compress()
}

pub fn ed25519_sign(seed: &[u8; 32], message: &[u8]) -> [u8; 64] {
    let h = sha512_bytes(seed);
    let mut a = [0u8; 32];
    a.copy_from_slice(&h[..32]);
    a[0] &= 248;
    a[31] &= 63;
    a[31] |= 64;
    let pk = EdPoint::basepoint().scalar_mul(&a).compress();

    let mut r_in = Vec::with_capacity(32 + message.len());
    r_in.extend_from_slice(&h[32..64]);
    r_in.extend_from_slice(message);
    let r_scalar = ed_mod_l(&sha512_bytes(&r_in));
    let big_r = EdPoint::basepoint().scalar_mul(&r_scalar).compress();

    let mut k_in = Vec::with_capacity(64 + message.len());
    k_in.extend_from_slice(&big_r);
    k_in.extend_from_slice(&pk);
    k_in.extend_from_slice(message);
    let k_scalar = ed_mod_l(&sha512_bytes(&k_in));

    // S = (r + k * a) mod L
    let mut prod = [0i64; 64];
    for i in 0..32 {
        prod[i] = r_scalar[i] as i64;
    }
    for i in 0..32 {
        for j in 0..32 {
            prod[i + j] += (k_scalar[i] as i64) * (a[j] as i64);
        }
    }
    let mut carry = 0i64;
    let mut prod_bytes = [0u8; 64];
    for i in 0..64 {
        let v = prod[i] + carry;
        prod_bytes[i] = (v & 0xff) as u8;
        carry = v >> 8;
    }
    let s = ed_mod_l(&prod_bytes);

    let mut sig = [0u8; 64];
    sig[..32].copy_from_slice(&big_r);
    sig[32..64].copy_from_slice(&s);
    sig
}

pub fn ed25519_verify(public_key: &[u8; 32], message: &[u8], signature: &[u8; 64]) -> bool {
    let Some(a_pt) = EdPoint::decompress(public_key) else {
        return false;
    };
    let mut r_bytes = [0u8; 32];
    r_bytes.copy_from_slice(&signature[..32]);
    let Some(r_pt) = EdPoint::decompress(&r_bytes) else {
        return false;
    };
    let mut s_bytes = [0u8; 32];
    s_bytes.copy_from_slice(&signature[32..64]);
    // RFC 8032 §5.1.7 requires S < L, which prevents malleable signatures.
    let mut wide = [0u8; 64];
    wide[..32].copy_from_slice(&s_bytes);
    if ed_mod_l(&wide) != s_bytes {
        return false;
    }

    let mut k_in = Vec::with_capacity(64 + message.len());
    k_in.extend_from_slice(&r_bytes);
    k_in.extend_from_slice(public_key);
    k_in.extend_from_slice(message);
    let k_scalar = ed_mod_l(&sha512_bytes(&k_in));

    let lhs = EdPoint::basepoint().scalar_mul(&s_bytes).compress();
    let rhs = r_pt.add(a_pt.scalar_mul(&k_scalar)).compress();
    ct_eq(&lhs, &rhs)
}

// ============================================================================
// RFC 8446 TLS 1.3 Record Layer & Handshake Engine
// ============================================================================

const TLS_CT_CHANGE_CIPHER_SPEC: u8 = 20;
const TLS_CT_ALERT: u8 = 21;
const TLS_CT_HANDSHAKE: u8 = 22;
const TLS_CT_APPLICATION_DATA: u8 = 23;

const TLS_HS_CLIENT_HELLO: u8 = 1;
const TLS_HS_SERVER_HELLO: u8 = 2;
const TLS_HS_NEW_SESSION_TICKET: u8 = 4;
const TLS_HS_ENCRYPTED_EXTENSIONS: u8 = 8;
const TLS_HS_CERTIFICATE: u8 = 11;
const TLS_HS_CERTIFICATE_REQUEST: u8 = 13;
const TLS_HS_CERTIFICATE_VERIFY: u8 = 15;
const TLS_HS_FINISHED: u8 = 20;
const TLS_HS_KEY_UPDATE: u8 = 24;
const TLS_HS_MESSAGE_HASH: u8 = 254;

const TLS_ALERT_HANDSHAKE_FAILURE: u8 = 40;
const TLS_ALERT_BAD_CERTIFICATE: u8 = 42;
const TLS_ALERT_DECRYPT_ERROR: u8 = 51;
const TLS_ALERT_CERTIFICATE_REQUIRED: u8 = 116;

const EXT_SERVER_NAME: u16 = 0x0000;
const EXT_SUPPORTED_GROUPS: u16 = 0x000a;
const EXT_SIGNATURE_ALGORITHMS: u16 = 0x000d;
const EXT_ALPN: u16 = 0x0010;
const EXT_SUPPORTED_VERSIONS: u16 = 0x002b;
const EXT_COOKIE: u16 = 0x002c;
const EXT_KEY_SHARE: u16 = 0x0033;

const GROUP_SECP256R1: u16 = 0x0017;
const GROUP_X25519: u16 = 0x001d;

const SIG_ECDSA_P256_SHA256: u16 = 0x0403;
const SIG_ECDSA_P384_SHA384: u16 = 0x0503;
const SIG_RSA_PSS_SHA256: u16 = 0x0804;
const SIG_RSA_PSS_SHA384: u16 = 0x0805;
const SIG_RSA_PSS_SHA512: u16 = 0x0806;
const SIG_ED25519: u16 = 0x0807;

/// The last three (RSA PKCS#1 v1.5) apply to certificate signatures only.
const OFFERED_SIGNATURE_SCHEMES: [u16; 9] = [
    SIG_ECDSA_P256_SHA256,
    SIG_ECDSA_P384_SHA384,
    SIG_ED25519,
    SIG_RSA_PSS_SHA256,
    SIG_RSA_PSS_SHA384,
    SIG_RSA_PSS_SHA512,
    0x0401,
    0x0501,
    0x0601,
];

/// Upper bound on one handshake message, so a peer cannot make us buffer without limit.
const MAX_HANDSHAKE_MESSAGE: usize = 256 * 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CipherSuite {
    Aes128GcmSha256,
    Aes256GcmSha384,
    ChaCha20Poly1305Sha256,
}

impl CipherSuite {
    /// Every suite in client preference order. ChaCha20-Poly1305 is first because it is faster
    /// than constant-time AES in software.
    pub const ALL: [CipherSuite; 3] = [
        CipherSuite::ChaCha20Poly1305Sha256,
        CipherSuite::Aes128GcmSha256,
        CipherSuite::Aes256GcmSha384,
    ];

    pub fn from_code(code: u16) -> Option<Self> {
        Self::ALL.into_iter().find(|suite| suite.code() == code)
    }

    pub fn code(self) -> u16 {
        match self {
            CipherSuite::Aes128GcmSha256 => 0x1301,
            CipherSuite::Aes256GcmSha384 => 0x1302,
            CipherSuite::ChaCha20Poly1305Sha256 => 0x1303,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            CipherSuite::Aes128GcmSha256 => "TLS_AES_128_GCM_SHA256",
            CipherSuite::Aes256GcmSha384 => "TLS_AES_256_GCM_SHA384",
            CipherSuite::ChaCha20Poly1305Sha256 => "TLS_CHACHA20_POLY1305_SHA256",
        }
    }

    fn hash(self) -> TranscriptHash {
        match self {
            CipherSuite::Aes256GcmSha384 => TranscriptHash::Sha384,
            CipherSuite::Aes128GcmSha256 | CipherSuite::ChaCha20Poly1305Sha256 => {
                TranscriptHash::Sha256
            }
        }
    }
}

/// Which cipher suite a server picks from the client's offer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CipherPolicy {
    /// The client's first supported suite.
    ClientOrder,
    /// AES-128-GCM when offered, otherwise the client's order.
    PreferAes128Gcm,
    /// Refuse clients that do not offer this suite.
    Only(CipherSuite),
}

impl CipherPolicy {
    pub fn from_prefer_aes_gcm(prefer_aes_gcm: bool) -> Self {
        if prefer_aes_gcm {
            CipherPolicy::PreferAes128Gcm
        } else {
            CipherPolicy::ClientOrder
        }
    }

    /// The policy for one RFC 8446 suite code: `0x1301`, `0x1302`, or `0x1303`.
    pub fn only_code(code: u16) -> Result<Self, String> {
        CipherSuite::from_code(code)
            .map(CipherPolicy::Only)
            .ok_or_else(|| format!("unsupported TLS 1.3 cipher suite 0x{code:04x}"))
    }

    fn select(self, offered: &[CipherSuite]) -> Option<CipherSuite> {
        let first = offered.first().copied();
        match self {
            CipherPolicy::ClientOrder => first,
            CipherPolicy::PreferAes128Gcm => offered
                .iter()
                .copied()
                .find(|suite| *suite == CipherSuite::Aes128GcmSha256)
                .or(first),
            CipherPolicy::Only(required) => offered.contains(&required).then_some(required),
        }
    }
}

enum RecordCipher {
    Aes128Gcm(Aes128Gcm),
    Aes256Gcm(Aes256Gcm),
    ChaCha20Poly1305([u8; 32]),
}

struct TrafficKeys {
    secret: Vec<u8>,
    suite: CipherSuite,
    cipher: RecordCipher,
    iv: [u8; 12],
    seq: u64,
}

impl TrafficKeys {
    fn from_secret(secret: &[u8], suite: CipherSuite) -> Self {
        fn expand<const N: usize>(hash: TranscriptHash, secret: &[u8], label: &[u8]) -> [u8; N] {
            let mut out = [0u8; N];
            out.copy_from_slice(&hash.expand_label(secret, label, b"", N));
            out
        }
        let hash = suite.hash();
        let cipher = match suite {
            CipherSuite::Aes128GcmSha256 => {
                RecordCipher::Aes128Gcm(Aes128Gcm::new(&expand(hash, secret, b"key")))
            }
            CipherSuite::Aes256GcmSha384 => {
                RecordCipher::Aes256Gcm(Aes256Gcm::new(&expand(hash, secret, b"key")))
            }
            CipherSuite::ChaCha20Poly1305Sha256 => {
                RecordCipher::ChaCha20Poly1305(expand(hash, secret, b"key"))
            }
        };
        Self {
            secret: secret.to_vec(),
            suite,
            cipher,
            iv: expand(hash, secret, b"iv"),
            seq: 0,
        }
    }

    /// RFC 8446 §7.2: the keys that follow a KeyUpdate.
    fn next_generation(&self) -> Self {
        let hash = self.suite.hash();
        let secret = hash.expand_label(&self.secret, b"traffic upd", b"", hash.output_len());
        Self::from_secret(&secret, self.suite)
    }

    fn next_nonce(&mut self) -> [u8; 12] {
        let mut nonce = self.iv;
        let seq_be = self.seq.to_be_bytes();
        for i in 0..8 {
            nonce[4 + i] ^= seq_be[i];
        }
        self.seq = self.seq.wrapping_add(1);
        nonce
    }

    fn seal(&mut self, aad: &[u8], plaintext: &[u8]) -> Vec<u8> {
        let nonce = self.next_nonce();
        match &self.cipher {
            RecordCipher::Aes128Gcm(gcm) => gcm.seal(&nonce, aad, plaintext),
            RecordCipher::Aes256Gcm(gcm) => gcm.seal(&nonce, aad, plaintext),
            RecordCipher::ChaCha20Poly1305(key) => {
                chacha20_poly1305_seal(key, &nonce, aad, plaintext)
            }
        }
    }

    fn open(&mut self, aad: &[u8], ciphertext: &[u8]) -> Result<Vec<u8>, String> {
        let nonce = self.next_nonce();
        match &self.cipher {
            RecordCipher::Aes128Gcm(gcm) => gcm.open(&nonce, aad, ciphertext),
            RecordCipher::Aes256Gcm(gcm) => gcm.open(&nonce, aad, ciphertext),
            RecordCipher::ChaCha20Poly1305(key) => {
                chacha20_poly1305_open(key, &nonce, aad, ciphertext)
            }
        }
    }
}

/// RFC 8446 §7.1 key schedule after the (EC)DHE exchange, without a PSK.
struct KeySchedule {
    hash: TranscriptHash,
    handshake_secret: Vec<u8>,
    client_handshake: Vec<u8>,
    server_handshake: Vec<u8>,
}

impl KeySchedule {
    /// `transcript` ends with the ServerHello.
    fn new(hash: TranscriptHash, shared: &[u8; 32], transcript: &[u8]) -> Self {
        let zeros = vec![0u8; hash.output_len()];
        let early_secret = hash.extract(&zeros, &zeros);
        let derived = hash.derive_secret(&early_secret, b"derived", &hash.digest(&[]));
        let handshake_secret = hash.extract(&derived, shared);
        let hello_hash = hash.digest(transcript);
        Self {
            hash,
            client_handshake: hash.derive_secret(&handshake_secret, b"c hs traffic", &hello_hash),
            server_handshake: hash.derive_secret(&handshake_secret, b"s hs traffic", &hello_hash),
            handshake_secret,
        }
    }

    /// Client and server application traffic secrets. `transcript` ends with the server's
    /// Finished message.
    fn application_secrets(&self, transcript: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let hash = self.hash;
        let derived = hash.derive_secret(&self.handshake_secret, b"derived", &hash.digest(&[]));
        let master_secret = hash.extract(&derived, &vec![0u8; hash.output_len()]);
        let finished_hash = hash.digest(transcript);
        (
            hash.derive_secret(&master_secret, b"c ap traffic", &finished_hash),
            hash.derive_secret(&master_secret, b"s ap traffic", &finished_hash),
        )
    }
}

fn finished_mac(hash: TranscriptHash, traffic_secret: &[u8], transcript: &[u8]) -> Vec<u8> {
    let key = hash.expand_label(traffic_secret, b"finished", b"", hash.output_len());
    hash.hmac(&key, &hash.digest(transcript))
}

fn tls_read_raw_record(tcp: &mut TcpStream) -> Result<(u8, Vec<u8>), String> {
    let mut hdr = [0u8; 5];
    tcp.read_exact(&mut hdr)
        .map_err(|e| format!("tls record header read failed: {e}"))?;
    let len = u16::from_be_bytes([hdr[3], hdr[4]]) as usize;
    if len > 16_640 {
        return Err(format!("tls record exceeds RFC 8446 limit ({len} bytes)"));
    }
    let mut body = vec![0u8; len];
    tcp.read_exact(&mut body)
        .map_err(|e| format!("tls record payload read failed: {e}"))?;
    Ok((hdr[0], body))
}

fn tls_write_raw_record(tcp: &mut TcpStream, ct: u8, payload: &[u8]) -> Result<(), String> {
    let mut record = vec![ct, 0x03, 0x03];
    push_vec16(&mut record, payload);
    tcp.write_all(&record)
        .map_err(|e| format!("tls record write failed: {e}"))
}

fn encrypted_record_header(len: usize) -> [u8; 5] {
    let len = (len as u16).to_be_bytes();
    [TLS_CT_APPLICATION_DATA, 0x03, 0x03, len[0], len[1]]
}

fn tls_write_encrypted(
    tcp: &mut TcpStream,
    keys: &mut TrafficKeys,
    inner_ct: u8,
    plaintext: &[u8],
) -> Result<(), String> {
    for chunk in plaintext.chunks(16_384) {
        let mut inner = Vec::with_capacity(chunk.len() + 1);
        inner.extend_from_slice(chunk);
        inner.push(inner_ct);
        let header = encrypted_record_header(inner.len() + 16);
        let mut record = header.to_vec();
        record.extend_from_slice(&keys.seal(&header, &inner));
        tcp.write_all(&record)
            .map_err(|e| format!("tls encrypted record write failed: {e}"))?;
    }
    Ok(())
}

fn tls_read_encrypted(
    tcp: &mut TcpStream,
    keys: &mut TrafficKeys,
) -> Result<(u8, Vec<u8>), String> {
    loop {
        let (outer_ct, body) = tls_read_raw_record(tcp)?;
        match outer_ct {
            TLS_CT_CHANGE_CIPHER_SPEC => continue,
            TLS_CT_APPLICATION_DATA => {}
            TLS_CT_ALERT => return Err(describe_alert(&body)),
            other => return Err(format!("unexpected outer TLS record type {other}")),
        }
        let mut inner = keys.open(&encrypted_record_header(body.len()), &body)?;
        while inner.last() == Some(&0) {
            inner.pop();
        }
        let inner_ct = inner
            .pop()
            .ok_or_else(|| "empty TLS 1.3 inner plaintext".to_string())?;
        return Ok((inner_ct, inner));
    }
}

fn describe_alert(alert: &[u8]) -> String {
    let code = alert.get(1).copied().unwrap_or(0);
    let name = match code {
        0 => "close_notify",
        10 => "unexpected_message",
        20 => "bad_record_mac",
        40 => "handshake_failure",
        42 => "bad_certificate",
        48 => "unknown_ca",
        51 => "decrypt_error",
        47 => "illegal_parameter",
        70 => "protocol_version",
        80 => "internal_error",
        109 => "missing_extension",
        112 => "unrecognized_name",
        116 => "certificate_required",
        120 => "no_application_protocol",
        _ => "alert",
    };
    format!("tls alert received: {name} (code {code})")
}

/// Removes one complete handshake message (header included) from the front of `buf`.
fn take_handshake_message(buf: &mut Vec<u8>) -> Result<Option<Vec<u8>>, String> {
    if buf.len() < 4 {
        return Ok(None);
    }
    let len = u32::from_be_bytes([0, buf[1], buf[2], buf[3]]) as usize;
    if len > MAX_HANDSHAKE_MESSAGE {
        return Err(format!("tls handshake message is too large ({len} bytes)"));
    }
    if buf.len() < 4 + len {
        return Ok(None);
    }
    Ok(Some(buf.drain(..4 + len).collect()))
}

/// Reads one plaintext handshake message, skipping middlebox ChangeCipherSpec records.
fn read_plaintext_handshake(tcp: &mut TcpStream, expected: u8) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    loop {
        if let Some(msg) = take_handshake_message(&mut buf)? {
            // Keys change after a hello, so no plaintext may follow it in the same record.
            if msg[0] != expected || !buf.is_empty() {
                return Err(format!(
                    "expected TLS handshake message {expected}, got {}",
                    msg[0]
                ));
            }
            return Ok(msg);
        }
        let (ct, body) = tls_read_raw_record(tcp)?;
        match ct {
            TLS_CT_CHANGE_CIPHER_SPEC if buf.is_empty() => {}
            TLS_CT_HANDSHAKE if !body.is_empty() => buf.extend_from_slice(&body),
            TLS_CT_ALERT => return Err(describe_alert(&body)),
            other => return Err(format!("unexpected TLS record type {other} during hello")),
        }
    }
}

/// Reads encrypted handshake messages that may be split or combined across records.
struct EncryptedHandshakeReader {
    keys: TrafficKeys,
    buf: Vec<u8>,
}

impl EncryptedHandshakeReader {
    fn new(keys: TrafficKeys) -> Self {
        Self {
            keys,
            buf: Vec::new(),
        }
    }

    fn next(&mut self, tcp: &mut TcpStream) -> Result<Vec<u8>, String> {
        loop {
            if let Some(msg) = take_handshake_message(&mut self.buf)? {
                return Ok(msg);
            }
            match tls_read_encrypted(tcp, &mut self.keys)? {
                (TLS_CT_HANDSHAKE, payload) => self.buf.extend_from_slice(&payload),
                (TLS_CT_ALERT, alert) => return Err(describe_alert(&alert)),
                (other, _) => {
                    return Err(format!("unexpected inner handshake record type {other}"));
                }
            }
        }
    }

    /// Checks a Finished message and that nothing follows it under the same keys.
    fn check_finished(&self, msg: &[u8], transcript: &[u8]) -> Result<(), String> {
        let body = handshake_body(msg, TLS_HS_FINISHED, "Finished")?;
        if !ct_eq(&finished_mac(self.keys.suite.hash(), &self.keys.secret, transcript), body) {
            return Err("TLS 1.3 Finished MAC mismatch".to_string());
        }
        if !self.buf.is_empty() {
            return Err("unexpected TLS handshake data after Finished".to_string());
        }
        Ok(())
    }
}

fn handshake_body<'a>(msg: &'a [u8], expected: u8, what: &str) -> Result<&'a [u8], String> {
    if msg[0] != expected {
        return Err(format!(
            "expected TLS 1.3 {what}, got handshake message {}",
            msg[0]
        ));
    }
    Ok(&msg[4..])
}

fn hs_wrap(hs_type: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![hs_type];
    push_vec24(&mut out, body);
    out
}

fn push_vec16(out: &mut Vec<u8>, body: &[u8]) {
    out.extend_from_slice(&(body.len() as u16).to_be_bytes());
    out.extend_from_slice(body);
}

fn push_vec24(out: &mut Vec<u8>, body: &[u8]) {
    out.extend_from_slice(&(body.len() as u32).to_be_bytes()[1..]);
    out.extend_from_slice(body);
}

fn push_extension(out: &mut Vec<u8>, ext_type: u16, body: &[u8]) {
    out.extend_from_slice(&ext_type.to_be_bytes());
    push_vec16(out, body);
}

fn alpn_extension_body(protocol: &str) -> Vec<u8> {
    let mut name = vec![protocol.len() as u8];
    name.extend_from_slice(protocol.as_bytes());
    let mut body = Vec::new();
    push_vec16(&mut body, &name);
    body
}

fn u16_vector(values: &[u16]) -> Vec<u8> {
    let bytes: Vec<u8> = values.iter().flat_map(|v| v.to_be_bytes()).collect();
    let mut out = Vec::new();
    push_vec16(&mut out, &bytes);
    out
}

/// Bounds-checked reader for TLS presentation-language structures.
struct WireReader<'a> {
    rest: &'a [u8],
}

impl<'a> WireReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { rest: bytes }
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], String> {
        if len > self.rest.len() {
            return Err("truncated TLS handshake message".to_string());
        }
        let (head, tail) = self.rest.split_at(len);
        self.rest = tail;
        Ok(head)
    }

    fn uint(&mut self, len: usize) -> Result<usize, String> {
        let bytes = self.take(len)?;
        Ok(bytes.iter().fold(0usize, |acc, &b| (acc << 8) | b as usize))
    }

    fn u16(&mut self) -> Result<u16, String> {
        self.uint(2).map(|v| v as u16)
    }

    /// A vector whose length prefix takes `prefix` bytes.
    fn vec(&mut self, prefix: usize) -> Result<&'a [u8], String> {
        let len = self.uint(prefix)?;
        self.take(len)
    }

    /// The extension block that ends most handshake messages.
    fn extensions(&mut self) -> Result<Vec<(u16, &'a [u8])>, String> {
        let mut block = WireReader::new(self.vec(2)?);
        let mut out: Vec<(u16, &'a [u8])> = Vec::new();
        while !block.rest.is_empty() {
            let ext_type = block.u16()?;
            if out.iter().any(|(seen, _)| *seen == ext_type) {
                return Err(format!("duplicate TLS extension 0x{ext_type:04x}"));
            }
            out.push((ext_type, block.vec(2)?));
        }
        Ok(out)
    }

    fn finish(&self) -> Result<(), String> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err("unexpected trailing data in TLS handshake message".to_string())
        }
    }
}

fn find_extension<'a>(extensions: &[(u16, &'a [u8])], wanted: u16) -> Option<&'a [u8]> {
    extensions
        .iter()
        .find(|(ext_type, _)| *ext_type == wanted)
        .map(|(_, body)| *body)
}

fn u16_list(bytes: &[u8]) -> Vec<u16> {
    bytes
        .chunks_exact(2)
        .map(|c| u16::from_be_bytes([c[0], c[1]]))
        .collect()
}

/// The protocol names inside an ALPN extension body.
fn parse_alpn(body: &[u8]) -> Result<Vec<String>, String> {
    let mut list = WireReader::new(WireReader::new(body).vec(2)?);
    let mut protocols = Vec::new();
    while !list.rest.is_empty() {
        protocols.push(String::from_utf8_lossy(list.vec(1)?).into_owned());
    }
    Ok(protocols)
}

fn random_array() -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&random_bytes(32));
    out
}

fn x25519_shared_secret(secret: &[u8; 32], peer: &[u8]) -> Result<[u8; 32], String> {
    let peer: &[u8; 32] = peer
        .try_into()
        .map_err(|_| "TLS X25519 key share must be 32 bytes".to_string())?;
    let shared = x25519(secret, peer);
    if ct_eq(&shared, &[0u8; 32]) {
        return Err("TLS 1.3 X25519 shared secret is all-zero".to_string());
    }
    Ok(shared)
}

/// The client's ephemeral key. P-256 is used only when a server asks for it by HelloRetryRequest.
enum ClientKeyShare {
    X25519([u8; 32]),
    Secp256r1([u8; 32]),
}

impl ClientKeyShare {
    fn generate(group: u16) -> Result<Self, String> {
        match group {
            GROUP_X25519 => Ok(ClientKeyShare::X25519(random_array())),
            GROUP_SECP256R1 => Ok(ClientKeyShare::Secp256r1(random_array())),
            other => Err(format!("server requested unsupported TLS group 0x{other:04x}")),
        }
    }

    fn group(&self) -> u16 {
        match self {
            ClientKeyShare::X25519(_) => GROUP_X25519,
            ClientKeyShare::Secp256r1(_) => GROUP_SECP256R1,
        }
    }

    fn public_key(&self) -> Result<Vec<u8>, String> {
        match self {
            ClientKeyShare::X25519(secret) => Ok(x25519_public_key(secret).to_vec()),
            ClientKeyShare::Secp256r1(secret) => Ok(p256_public_key(secret)?.to_vec()),
        }
    }

    fn shared_secret(&self, peer: &[u8]) -> Result<[u8; 32], String> {
        match self {
            ClientKeyShare::X25519(secret) => x25519_shared_secret(secret, peer),
            ClientKeyShare::Secp256r1(secret) => p256_ecdh(secret, peer),
        }
    }
}

/// The ClientHello fields that must stay the same after a HelloRetryRequest.
struct ClientHelloIdentity<'a> {
    random: [u8; 32],
    session_id: [u8; 32],
    host: &'a str,
    alpn: Option<&'a str>,
    cipher_suites: &'a [CipherSuite],
}

impl ClientHelloIdentity<'_> {
    fn build(&self, share: &ClientKeyShare, cookie: Option<&[u8]>) -> Result<Vec<u8>, String> {
        let mut body = vec![0x03, 0x03]; // legacy_version = TLS 1.2
        body.extend_from_slice(&self.random);
        body.push(self.session_id.len() as u8);
        body.extend_from_slice(&self.session_id);
        let suites: Vec<u16> = self.cipher_suites.iter().map(|suite| suite.code()).collect();
        body.extend_from_slice(&u16_vector(&suites));
        body.extend_from_slice(&[1, 0]); // legacy_compression_methods = [null]

        let mut exts = Vec::new();
        let sni = self.host.trim_end_matches('.');
        if !sni.is_empty() && parse_ip_literal(sni).is_none() {
            let mut name = vec![0u8]; // host_name
            push_vec16(&mut name, sni.as_bytes());
            let mut list = Vec::new();
            push_vec16(&mut list, &name);
            push_extension(&mut exts, EXT_SERVER_NAME, &list);
        }
        push_extension(&mut exts, EXT_SUPPORTED_VERSIONS, &[2, 0x03, 0x04]);

        let groups = u16_vector(&[GROUP_X25519, GROUP_SECP256R1]);
        push_extension(&mut exts, EXT_SUPPORTED_GROUPS, &groups);
        let schemes = u16_vector(&OFFERED_SIGNATURE_SCHEMES);
        push_extension(&mut exts, EXT_SIGNATURE_ALGORITHMS, &schemes);

        let mut entry = share.group().to_be_bytes().to_vec();
        push_vec16(&mut entry, &share.public_key()?);
        let mut shares = Vec::new();
        push_vec16(&mut shares, &entry);
        push_extension(&mut exts, EXT_KEY_SHARE, &shares);

        if let Some(protocol) = self.alpn.filter(|p| !p.is_empty()) {
            push_extension(&mut exts, EXT_ALPN, &alpn_extension_body(protocol));
        }
        if let Some(cookie) = cookie {
            push_extension(&mut exts, EXT_COOKIE, cookie);
        }
        push_vec16(&mut body, &exts);
        Ok(hs_wrap(TLS_HS_CLIENT_HELLO, &body))
    }
}

struct ServerHello {
    suite: CipherSuite,
    kind: ServerHelloKind,
}

enum ServerHelloKind {
    Accepted { group: u16, public_key: Vec<u8> },
    Retry { group: Option<u16>, cookie: Option<Vec<u8>> },
}

fn parse_server_hello(msg: &[u8], session_id: &[u8]) -> Result<ServerHello, String> {
    let mut reader = WireReader::new(handshake_body(msg, TLS_HS_SERVER_HELLO, "ServerHello")?);
    reader.u16()?; // legacy_version
    let random = reader.take(32)?;
    let echoed_session_id = reader.vec(1)?;
    let cipher = reader.u16()?;
    let compression = reader.uint(1)?;
    // Servers limited to TLS 1.2 may omit the extension block.
    let extensions = if reader.rest.is_empty() {
        Vec::new()
    } else {
        reader.extensions()?
    };
    reader.finish()?;
    if find_extension(&extensions, EXT_SUPPORTED_VERSIONS) != Some(&[0x03, 0x04]) {
        return Err("server did not negotiate TLS 1.3".to_string());
    }
    if echoed_session_id != session_id || compression != 0 {
        return Err("ServerHello does not match the ClientHello".to_string());
    }
    let suite = CipherSuite::from_code(cipher)
        .ok_or_else(|| format!("unsupported TLS 1.3 cipher suite 0x{cipher:04x}"))?;

    let key_share = find_extension(&extensions, EXT_KEY_SHARE);
    // RFC 8446 §4.1.3: a HelloRetryRequest is a ServerHello with this fixed random.
    let kind = if random == sha256_bytes(b"HelloRetryRequest") {
        ServerHelloKind::Retry {
            group: key_share.map(|body| WireReader::new(body).u16()).transpose()?,
            cookie: find_extension(&extensions, EXT_COOKIE).map(<[u8]>::to_vec),
        }
    } else {
        let body = key_share.ok_or_else(|| "ServerHello missing key_share".to_string())?;
        let mut share = WireReader::new(body);
        ServerHelloKind::Accepted {
            group: share.u16()?,
            public_key: share.vec(2)?.to_vec(),
        }
    };
    Ok(ServerHello { suite, kind })
}

struct ClientHello {
    session_id: Vec<u8>,
    suites: Vec<CipherSuite>,
    signature_schemes: Vec<u16>,
    supported_groups: Vec<u16>,
    x25519_public: Option<Vec<u8>>,
    alpn: Vec<String>,
}

fn parse_client_hello(msg: &[u8]) -> Result<ClientHello, String> {
    let mut reader = WireReader::new(handshake_body(msg, TLS_HS_CLIENT_HELLO, "ClientHello")?);
    reader.u16()?; // legacy_version
    reader.take(32)?; // random
    let session_id = reader.vec(1)?.to_vec();
    let suites = u16_list(reader.vec(2)?)
        .into_iter()
        .filter_map(CipherSuite::from_code)
        .collect();
    reader.vec(1)?; // legacy_compression_methods
    let extensions = reader.extensions()?;
    reader.finish()?;

    let versions = find_extension(&extensions, EXT_SUPPORTED_VERSIONS)
        .map(|body| WireReader::new(body).vec(1))
        .transpose()?
        .unwrap_or_default();
    if !u16_list(versions).contains(&0x0304) {
        return Err("client does not support TLS 1.3".to_string());
    }
    let signature_schemes = find_extension(&extensions, EXT_SIGNATURE_ALGORITHMS)
        .map(|body| WireReader::new(body).vec(2))
        .transpose()?
        .map(u16_list)
        .unwrap_or_default();
    let supported_groups = find_extension(&extensions, EXT_SUPPORTED_GROUPS)
        .map(|body| WireReader::new(body).vec(2))
        .transpose()?
        .map(u16_list)
        .unwrap_or_default();
    let mut x25519_public = None;
    if let Some(body) = find_extension(&extensions, EXT_KEY_SHARE) {
        let mut shares = WireReader::new(WireReader::new(body).vec(2)?);
        while !shares.rest.is_empty() {
            let group = shares.u16()?;
            let public_key = shares.vec(2)?;
            if group == GROUP_X25519 {
                x25519_public = Some(public_key.to_vec());
            }
        }
    }
    Ok(ClientHello {
        session_id,
        suites,
        signature_schemes,
        supported_groups,
        x25519_public,
        alpn: match find_extension(&extensions, EXT_ALPN) {
            Some(body) => parse_alpn(body)?,
            None => Vec::new(),
        },
    })
}

/// The side of the connection that proves possession of a certificate key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Signer {
    Server,
    Client,
}

/// RFC 8446 §4.4.3: the content covered by a CertificateVerify signature.
fn tls_cert_verify_input(signer: Signer, hash: TranscriptHash, transcript: &[u8]) -> Vec<u8> {
    let context: &[u8] = match signer {
        Signer::Server => b"TLS 1.3, server CertificateVerify\0",
        Signer::Client => b"TLS 1.3, client CertificateVerify\0",
    };
    let mut out = vec![0x20u8; 64];
    out.extend_from_slice(context);
    out.extend_from_slice(&hash.digest(transcript));
    out
}

fn build_certificate(request_context: &[u8], chain_der: &[Vec<u8>]) -> Vec<u8> {
    let mut entries = Vec::new();
    for der in chain_der {
        push_vec24(&mut entries, der);
        push_vec16(&mut entries, &[]);
    }
    let mut body = vec![request_context.len() as u8];
    body.extend_from_slice(request_context);
    push_vec24(&mut body, &entries);
    hs_wrap(TLS_HS_CERTIFICATE, &body)
}

fn build_certificate_verify(
    signer: Signer,
    key: &CertKey,
    hash: TranscriptHash,
    transcript: &[u8],
) -> Result<Vec<u8>, String> {
    let mut body = signature_scheme(key).to_be_bytes().to_vec();
    push_vec16(&mut body, &key.sign(&tls_cert_verify_input(signer, hash, transcript))?);
    Ok(hs_wrap(TLS_HS_CERTIFICATE_VERIFY, &body))
}

fn signature_scheme(key: &CertKey) -> u16 {
    match key {
        CertKey::P256(_) => SIG_ECDSA_P256_SHA256,
        CertKey::Ed25519(_) => SIG_ED25519,
    }
}

/// The certificates in a handshake-time Certificate message, whose request context is empty.
fn parse_certificate_chain(msg: &[u8]) -> Result<Vec<Vec<u8>>, String> {
    let mut reader = WireReader::new(handshake_body(msg, TLS_HS_CERTIFICATE, "Certificate")?);
    if !reader.vec(1)?.is_empty() {
        return Err("TLS Certificate has an unexpected request context".to_string());
    }
    let mut list = WireReader::new(reader.vec(3)?);
    reader.finish()?;
    let mut chain = Vec::new();
    while !list.rest.is_empty() {
        chain.push(list.vec(3)?.to_vec());
        list.vec(2)?; // per-certificate extensions
    }
    Ok(chain)
}

/// A server's request for a client certificate (RFC 8446 §4.3.2).
struct CertificateRequest {
    context: Vec<u8>,
    signature_schemes: Vec<u16>,
}

impl CertificateRequest {
    fn build() -> Vec<u8> {
        let mut exts = Vec::new();
        let schemes = u16_vector(&OFFERED_SIGNATURE_SCHEMES);
        push_extension(&mut exts, EXT_SIGNATURE_ALGORITHMS, &schemes);
        let mut body = vec![0u8]; // certificate_request_context
        push_vec16(&mut body, &exts);
        hs_wrap(TLS_HS_CERTIFICATE_REQUEST, &body)
    }

    fn parse(msg: &[u8]) -> Result<Self, String> {
        let body = handshake_body(msg, TLS_HS_CERTIFICATE_REQUEST, "CertificateRequest")?;
        let mut reader = WireReader::new(body);
        let context = reader.vec(1)?.to_vec();
        let extensions = reader.extensions()?;
        reader.finish()?;
        let schemes = find_extension(&extensions, EXT_SIGNATURE_ALGORITHMS)
            .ok_or_else(|| "CertificateRequest missing signature_algorithms".to_string())?;
        Ok(Self {
            context,
            signature_schemes: u16_list(WireReader::new(schemes).vec(2)?),
        })
    }
}

/// Checks possession of the leaf certificate's private key over the handshake transcript.
fn check_certificate_verify(
    msg: &[u8],
    leaf: &X509Cert,
    signer: Signer,
    hash: TranscriptHash,
    transcript: &[u8],
) -> Result<(), String> {
    let body = handshake_body(msg, TLS_HS_CERTIFICATE_VERIFY, "CertificateVerify")?;
    let mut reader = WireReader::new(body);
    let scheme = reader.u16()?;
    let signature = reader.vec(2)?;
    reader.finish()?;
    let alg = match (scheme, &leaf.spki) {
        (SIG_ED25519, _) => SigAlg::Ed25519,
        // TLS 1.3 binds each ECDSA scheme to one curve.
        (SIG_ECDSA_P256_SHA256, Spki::EcdsaP256(_)) => SigAlg::Ecdsa(HashAlg::Sha256),
        (SIG_ECDSA_P384_SHA384, Spki::EcdsaP384(_)) => SigAlg::Ecdsa(HashAlg::Sha384),
        (SIG_RSA_PSS_SHA256, _) => SigAlg::RsaPss(HashAlg::Sha256),
        (SIG_RSA_PSS_SHA384, _) => SigAlg::RsaPss(HashAlg::Sha384),
        (SIG_RSA_PSS_SHA512, _) => SigAlg::RsaPss(HashAlg::Sha512),
        _ => {
            return Err(format!(
                "TLS 1.3 CertificateVerify scheme 0x{scheme:04x} does not match the certificate key"
            ));
        }
    };
    leaf.spki
        .verify(&alg, &tls_cert_verify_input(signer, hash, transcript), signature)
        .map_err(|e| format!("TLS 1.3 CertificateVerify failed: {e}"))
}

/// Reads the client's Certificate and CertificateVerify and verifies them against `client_cas`.
/// Appends both messages to the transcript. An error carries the alert to send.
fn authenticate_client(
    tcp: &mut TcpStream,
    reader: &mut EncryptedHandshakeReader,
    client_cas: &[X509Cert],
    transcript: &mut Vec<u8>,
) -> Result<X509Cert, (u8, String)> {
    let bad_certificate = |e| (TLS_ALERT_BAD_CERTIFICATE, e);
    let msg = reader.next(tcp).map_err(bad_certificate)?;
    let chain_der = parse_certificate_chain(&msg).map_err(bad_certificate)?;
    transcript.extend_from_slice(&msg);
    if chain_der.is_empty() {
        return Err((
            TLS_ALERT_CERTIFICATE_REQUIRED,
            "client sent no certificate but the server requires one".to_string(),
        ));
    }
    verify_x509_client_chain(&chain_der, client_cas, unix_now()).map_err(|e| {
        bad_certificate(format!("TLS client certificate verification failed: {e}"))
    })?;
    let leaf = X509Cert::parse(&chain_der[0]).map_err(bad_certificate)?;

    let msg = reader.next(tcp).map_err(bad_certificate)?;
    let hash = reader.keys.suite.hash();
    check_certificate_verify(&msg, &leaf, Signer::Client, hash, transcript)
        .map_err(|e| (TLS_ALERT_DECRYPT_ERROR, e))?;
    transcript.extend_from_slice(&msg);
    Ok(leaf)
}

/// How a client decides whether to trust the server's certificate. Every mode checks that the
/// server holds the certificate's private key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TlsVerifyMode {
    /// Accept any certificate from a loopback peer. Use the system roots for all other hosts.
    LoopbackOrSystemCa,
    StrictSystemCa,
    CustomCaPem(String),
    Insecure,
}

impl TlsVerifyMode {
    /// Full verification against `ca_pem`, or against the system roots when it is blank.
    pub fn from_ca_pem(ca_pem: &str) -> Self {
        if ca_pem.trim().is_empty() {
            TlsVerifyMode::StrictSystemCa
        } else {
            TlsVerifyMode::CustomCaPem(ca_pem.to_string())
        }
    }

    /// The roots to verify against, or `None` when the chain is not verified.
    fn roots(&self, host: &str, tcp: &TcpStream) -> Result<Option<Vec<X509Cert>>, String> {
        match self {
            TlsVerifyMode::Insecure => Ok(None),
            TlsVerifyMode::LoopbackOrSystemCa if is_loopback(host, tcp) => Ok(None),
            TlsVerifyMode::LoopbackOrSystemCa | TlsVerifyMode::StrictSystemCa => {
                load_system_root_cas().map(Some)
            }
            TlsVerifyMode::CustomCaPem(pem) => parse_root_cas(pem).map(Some),
        }
    }
}

fn parse_ip_literal(host: &str) -> Option<IpAddr> {
    host.trim_start_matches('[').trim_end_matches(']').parse().ok()
}

/// Requires both a loopback name and a loopback peer, so a DNS answer cannot relax verification.
fn is_loopback(host: &str, tcp: &TcpStream) -> bool {
    let named_loopback = match parse_ip_literal(host) {
        Some(ip) => ip.is_loopback(),
        None => host.trim_end_matches('.').eq_ignore_ascii_case("localhost"),
    };
    named_loopback && tcp.peer_addr().is_ok_and(|peer| peer.ip().is_loopback())
}

pub(crate) fn unix_now() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0)
}

/// Splits `host[:port]`, including bracketed IPv6 literals. The port defaults to 443.
pub fn split_https_authority(authority: &str) -> Result<(&str, u16), String> {
    split_authority(authority, 443)
}

fn split_authority(authority: &str, default_port: u16) -> Result<(&str, u16), String> {
    let invalid = || format!("invalid host or port in '{authority}'");
    let (host, port) = match authority.strip_prefix('[') {
        Some(rest) => {
            let (host, tail) = rest.split_once(']').ok_or_else(invalid)?;
            let port = match tail {
                "" => None,
                _ => Some(tail.strip_prefix(':').ok_or_else(invalid)?),
            };
            (host, port)
        }
        None => match authority.split_once(':') {
            Some((host, port)) => (host, Some(port)),
            None => (authority, None),
        },
    };
    let port = match port {
        Some(p) => p.parse::<u16>().map_err(|_| invalid())?,
        None => default_port,
    };
    if host.is_empty() {
        return Err(invalid());
    }
    Ok((host, port))
}

/// The certificate chain (leaf first), private key, and preferences of a TLS server.
#[derive(Clone)]
pub struct ServerIdentity {
    pub chain_der: Vec<Vec<u8>>,
    pub key: CertKey,
    pub cipher_policy: CipherPolicy,
    /// When set, every client must present a certificate that chains to one of these CAs.
    pub client_cas: Option<Vec<X509Cert>>,
}

impl ServerIdentity {
    /// A throwaway identity for loopback development servers.
    pub fn self_signed_localhost() -> Result<Self, String> {
        Self::self_signed(&random_array(), "localhost")
    }

    fn self_signed(seed: &[u8; 32], cn: &str) -> Result<Self, String> {
        let spec = CertSpec {
            subject_cn: cn.to_string(),
            issuer_cn: cn.to_string(),
            serial: 1,
            not_before_unix: 1_735_689_600, // 2025-01-01
            not_after_unix: 2_051_222_400,  // 2035-01-01
            is_ca: false,
            path_len: None,
            san_dns: vec![cn.to_string()],
            san_ips: vec![IpAddr::from([127, 0, 0, 1])],
        };
        Ok(Self {
            chain_der: vec![mint_x509_v3_ed25519(&spec, seed, seed)?],
            key: CertKey::Ed25519(*seed),
            cipher_policy: CipherPolicy::ClientOrder,
            client_cas: None,
        })
    }
}

/// The certificate chain (leaf first) and private key a client presents for mutual TLS.
#[derive(Clone)]
pub struct ClientIdentity {
    chain_der: Vec<Vec<u8>>,
    key: CertKey,
}

impl ClientIdentity {
    pub fn new(chain_der: Vec<Vec<u8>>, key: CertKey) -> Result<Self, String> {
        let leaf = chain_der
            .first()
            .ok_or_else(|| "client certificate chain is empty".to_string())?;
        if !key.matches_cert(&X509Cert::parse(leaf)?) {
            return Err("client private key does not match the client certificate".to_string());
        }
        Ok(Self { chain_der, key })
    }

    /// Loads a PEM chain and a PKCS#8 or SEC 1 PEM key.
    pub fn from_pem(cert_pem: &str, key_pem: &str) -> Result<Self, String> {
        Self::new(parse_pem_certs(cert_pem)?, parse_pem_private_key(key_pem)?)
    }
}

/// What a client offers and how it verifies the server.
pub struct TlsClientConfig<'a> {
    pub alpn: Option<&'a str>,
    pub mode: &'a TlsVerifyMode,
    /// Presented when the server requests a client certificate.
    pub identity: Option<&'a ClientIdentity>,
    /// Offered suites in preference order.
    pub cipher_suites: &'a [CipherSuite],
}

impl<'a> TlsClientConfig<'a> {
    pub fn new(alpn: Option<&'a str>, mode: &'a TlsVerifyMode) -> Self {
        Self {
            alpn,
            mode,
            identity: None,
            cipher_suites: &CipherSuite::ALL,
        }
    }
}

pub struct TlsStream {
    tcp: TcpStream,
    read_keys: TrafficKeys,
    write_keys: TrafficKeys,
    pub negotiated_alpn: String,
    pub negotiated_cipher: String,
    /// The peer certificate's name. Empty when the peer did not present a certificate.
    pub peer_subject: String,
    /// True only when the peer's chain was verified against a CA, including the hostname when
    /// the peer is a server.
    pub verified_chain: bool,
    read_buf: Vec<u8>,
    post_handshake_buf: Vec<u8>,
}

impl TlsStream {
    /// Connects with [`TlsVerifyMode::LoopbackOrSystemCa`].
    pub fn connect(host: &str, port: u16, alpn: Option<&str>) -> Result<Self, String> {
        Self::connect_with_mode(host, port, alpn, &TlsVerifyMode::LoopbackOrSystemCa)
    }

    /// Connects with full chain, hostname, and validity verification for every host, including
    /// loopback. Uses `ca_pem` when it is not blank, otherwise the system roots.
    pub fn connect_verified(
        host: &str,
        port: u16,
        alpn: Option<&str>,
        ca_pem: Option<&str>,
    ) -> Result<Self, String> {
        let mode = TlsVerifyMode::from_ca_pem(ca_pem.unwrap_or_default());
        Self::connect_with_mode(host, port, alpn, &mode)
    }

    pub fn connect_with_mode(
        host: &str,
        port: u16,
        alpn: Option<&str>,
        mode: &TlsVerifyMode,
    ) -> Result<Self, String> {
        Self::connect_with_config(host, port, &TlsClientConfig::new(alpn, mode))
    }

    /// A server checks a client certificate after this returns. When it rejects the client, the
    /// next read reports the server's alert.
    pub fn connect_with_config(
        host: &str,
        port: u16,
        config: &TlsClientConfig,
    ) -> Result<Self, String> {
        let alpn = config.alpn;
        let mut tcp = TcpStream::connect((host, port))
            .map_err(|e| format!("tls connect to {host}:{port} failed: {e}"))?;
        let _ = tcp.set_read_timeout(Some(Duration::from_secs(10)));
        let _ = tcp.set_write_timeout(Some(Duration::from_secs(10)));
        let roots = config.mode.roots(host, &tcp)?;

        let hello = ClientHelloIdentity {
            random: random_array(),
            session_id: random_array(),
            host,
            alpn,
            cipher_suites: config.cipher_suites,
        };
        let mut share = ClientKeyShare::generate(GROUP_X25519)?;
        let mut transcript = hello.build(&share, None)?;
        tls_write_raw_record(&mut tcp, TLS_CT_HANDSHAKE, &transcript)?;

        let mut msg = read_plaintext_handshake(&mut tcp, TLS_HS_SERVER_HELLO)?;
        let mut server_hello = parse_server_hello(&msg, &hello.session_id)?;
        if let ServerHelloKind::Retry { group, cookie } = &server_hello.kind {
            if group.is_none() && cookie.is_none() || *group == Some(share.group()) {
                return Err("HelloRetryRequest does not change the ClientHello".to_string());
            }
            if let Some(group) = group {
                share = ClientKeyShare::generate(*group)?;
            }
            let retry = hello.build(&share, cookie.as_deref())?;
            // RFC 8446 §4.4.1: the first ClientHello is replaced by its hash.
            let first_hello_hash = server_hello.suite.hash().digest(&transcript);
            transcript = hs_wrap(TLS_HS_MESSAGE_HASH, &first_hello_hash);
            transcript.extend_from_slice(&msg);
            transcript.extend_from_slice(&retry);
            tls_write_raw_record(&mut tcp, TLS_CT_HANDSHAKE, &retry)?;

            let retry_suite = server_hello.suite;
            msg = read_plaintext_handshake(&mut tcp, TLS_HS_SERVER_HELLO)?;
            server_hello = parse_server_hello(&msg, &hello.session_id)?;
            if server_hello.suite != retry_suite {
                return Err("server changed cipher suite after HelloRetryRequest".to_string());
            }
        }
        transcript.extend_from_slice(&msg);
        let suite = server_hello.suite;
        if !config.cipher_suites.contains(&suite) {
            return Err(format!("server selected unoffered cipher suite {}", suite.name()));
        }
        let hash = suite.hash();
        let shared = match server_hello.kind {
            ServerHelloKind::Accepted { group, public_key } if group == share.group() => {
                share.shared_secret(&public_key)?
            }
            ServerHelloKind::Accepted { group, .. } => {
                return Err(format!("server selected unoffered TLS group 0x{group:04x}"));
            }
            ServerHelloKind::Retry { .. } => {
                return Err("server sent a second HelloRetryRequest".to_string());
            }
        };

        let schedule = KeySchedule::new(hash, &shared, &transcript);
        let mut write_keys = TrafficKeys::from_secret(&schedule.client_handshake, suite);
        let mut reader =
            EncryptedHandshakeReader::new(TrafficKeys::from_secret(&schedule.server_handshake, suite));

        let msg = reader.next(&mut tcp)?;
        let negotiated_alpn = {
            let body = handshake_body(&msg, TLS_HS_ENCRYPTED_EXTENSIONS, "EncryptedExtensions")?;
            let extensions = WireReader::new(body).extensions()?;
            match find_extension(&extensions, EXT_ALPN).map(parse_alpn).transpose()?.as_deref() {
                None => String::new(),
                Some([selected]) if alpn == Some(selected) => selected.clone(),
                Some(_) => return Err("server selected an unoffered ALPN protocol".to_string()),
            }
        };
        transcript.extend_from_slice(&msg);

        let mut msg = reader.next(&mut tcp)?;
        let mut certificate_request = None;
        if msg[0] == TLS_HS_CERTIFICATE_REQUEST {
            certificate_request = Some(CertificateRequest::parse(&msg)?);
            transcript.extend_from_slice(&msg);
            msg = reader.next(&mut tcp)?;
        }
        let chain_der = parse_certificate_chain(&msg)?;
        if chain_der.is_empty() {
            return Err("server sent no certificate".to_string());
        }
        transcript.extend_from_slice(&msg);

        let certificate_verify = reader.next(&mut tcp)?;
        let checked = X509Cert::parse(&chain_der[0]).and_then(|leaf| {
            check_certificate_verify(
                &certificate_verify,
                &leaf,
                Signer::Server,
                hash,
                &transcript,
            )?;
            if let Some(roots) = &roots {
                verify_x509_chain(&chain_der, roots, host, unix_now())
                    .map_err(|e| format!("TLS certificate verification failed: {e}"))?;
            }
            Ok(leaf)
        });
        let leaf = match checked {
            Ok(leaf) => leaf,
            Err(e) => {
                let alert = [2, TLS_ALERT_BAD_CERTIFICATE];
                let _ = tls_write_encrypted(&mut tcp, &mut write_keys, TLS_CT_ALERT, &alert);
                return Err(e);
            }
        };
        transcript.extend_from_slice(&certificate_verify);

        let msg = reader.next(&mut tcp)?;
        reader.check_finished(&msg, &transcript)?;
        transcript.extend_from_slice(&msg);
        let (client_app, server_app) = schedule.application_secrets(&transcript);

        // Middlebox compatibility (RFC 8446 §D.4), then the client's final flight.
        tls_write_raw_record(&mut tcp, TLS_CT_CHANGE_CIPHER_SPEC, &[1])?;
        let flight_start = transcript.len();
        if let Some(request) = &certificate_request {
            // An empty certificate list declines client authentication (RFC 8446 §4.4.2).
            let identity = config.identity.filter(|identity| {
                request.signature_schemes.contains(&signature_scheme(&identity.key))
            });
            let chain = identity.map_or(&[][..], |identity| identity.chain_der.as_slice());
            transcript.extend_from_slice(&build_certificate(&request.context, chain));
            if let Some(identity) = identity {
                let verify =
                    build_certificate_verify(Signer::Client, &identity.key, hash, &transcript)?;
                transcript.extend_from_slice(&verify);
            }
        }
        let mac = finished_mac(hash, &schedule.client_handshake, &transcript);
        transcript.extend_from_slice(&hs_wrap(TLS_HS_FINISHED, &mac));
        let flight = &transcript[flight_start..];
        tls_write_encrypted(&mut tcp, &mut write_keys, TLS_CT_HANDSHAKE, flight)?;

        Ok(Self {
            tcp,
            read_keys: TrafficKeys::from_secret(&server_app, suite),
            write_keys: TrafficKeys::from_secret(&client_app, suite),
            negotiated_alpn,
            negotiated_cipher: suite.name().to_string(),
            peer_subject: leaf.label(),
            verified_chain: roots.is_some(),
            read_buf: Vec::new(),
            post_handshake_buf: Vec::new(),
        })
    }

    /// Accepts a TLS 1.3 client with a self-signed Ed25519 certificate for `cn`.
    pub fn accept(tcp: TcpStream, cert_seed: &[u8; 32], cn: &str) -> Result<Self, String> {
        Self::accept_with_identity(tcp, &ServerIdentity::self_signed(cert_seed, cn)?, None)
    }

    /// Accepts a TLS 1.3 client with the given certificate chain. When `protocol` is set, it is
    /// the only ALPN protocol served. Otherwise the client's first choice is selected.
    ///
    /// When the identity has `client_cas`, the client must authenticate with a certificate.
    pub fn accept_with_identity(
        mut tcp: TcpStream,
        identity: &ServerIdentity,
        protocol: Option<&str>,
    ) -> Result<Self, String> {
        let _ = tcp.set_read_timeout(Some(Duration::from_secs(10)));
        let _ = tcp.set_write_timeout(Some(Duration::from_secs(10)));

        let mut transcript = read_plaintext_handshake(&mut tcp, TLS_HS_CLIENT_HELLO)?;
        let hello = parse_client_hello(&transcript)?;
        let Some(suite) = identity.cipher_policy.select(&hello.suites) else {
            let alert = [2, TLS_ALERT_HANDSHAKE_FAILURE];
            let _ = tls_write_raw_record(&mut tcp, TLS_CT_ALERT, &alert);
            return Err("no TLS 1.3 cipher suite in common with the client".to_string());
        };
        let hash = suite.hash();
        let scheme = signature_scheme(&identity.key);
        if !hello.signature_schemes.contains(&scheme) {
            return Err(format!("client does not accept signature scheme 0x{scheme:04x}"));
        }
        let negotiated_alpn = match protocol {
            Some(p) if hello.alpn.is_empty() || hello.alpn.iter().any(|o| o == p) => {
                if hello.alpn.is_empty() { "" } else { p }.to_string()
            }
            Some(p) => return Err(format!("client does not offer the '{p}' protocol")),
            None => hello.alpn.first().cloned().unwrap_or_default(),
        };

        let mut sent_ccs = false;
        let client_x25519_public = match hello.x25519_public {
            Some(pk) => pk,
            None => {
                if !hello.supported_groups.contains(&GROUP_X25519) {
                    let alert = [2, TLS_ALERT_HANDSHAKE_FAILURE];
                    let _ = tls_write_raw_record(&mut tcp, TLS_CT_ALERT, &alert);
                    return Err("ClientHello does not support X25519".to_string());
                }
                // RFC 8446 §4.1.4 & §4.4.1: request an X25519 key_share via HelloRetryRequest.
                let mut hrr_body = vec![0x03, 0x03];
                hrr_body.extend_from_slice(&sha256_bytes(b"HelloRetryRequest"));
                hrr_body.push(hello.session_id.len() as u8);
                hrr_body.extend_from_slice(&hello.session_id);
                hrr_body.extend_from_slice(&suite.code().to_be_bytes());
                hrr_body.push(0);
                let mut hrr_exts = Vec::new();
                push_extension(&mut hrr_exts, EXT_SUPPORTED_VERSIONS, &[0x03, 0x04]);
                push_extension(&mut hrr_exts, EXT_KEY_SHARE, &GROUP_X25519.to_be_bytes());
                push_vec16(&mut hrr_body, &hrr_exts);
                let hrr = hs_wrap(TLS_HS_SERVER_HELLO, &hrr_body);
                let first_hash = hash.digest(&transcript);
                transcript = hs_wrap(TLS_HS_MESSAGE_HASH, &first_hash);
                transcript.extend_from_slice(&hrr);
                tls_write_raw_record(&mut tcp, TLS_CT_HANDSHAKE, &hrr)?;
                tls_write_raw_record(&mut tcp, TLS_CT_CHANGE_CIPHER_SPEC, &[1])?;
                sent_ccs = true;

                let retry_msg = read_plaintext_handshake(&mut tcp, TLS_HS_CLIENT_HELLO)?;
                let retry_hello = parse_client_hello(&retry_msg)?;
                if retry_hello.session_id != hello.session_id
                    || !retry_hello.suites.contains(&suite)
                {
                    let alert = [2, TLS_ALERT_HANDSHAKE_FAILURE];
                    let _ = tls_write_raw_record(&mut tcp, TLS_CT_ALERT, &alert);
                    return Err("retried ClientHello changed session or cipher suite".to_string());
                }
                transcript.extend_from_slice(&retry_msg);
                retry_hello
                    .x25519_public
                    .ok_or_else(|| "retried ClientHello missing X25519 key_share".to_string())?
            }
        };

        let server_secret = random_array();
        let shared = x25519_shared_secret(&server_secret, &client_x25519_public)?;
        let mut body = vec![0x03, 0x03];
        body.extend_from_slice(&random_array());
        body.push(hello.session_id.len() as u8);
        body.extend_from_slice(&hello.session_id);
        body.extend_from_slice(&suite.code().to_be_bytes());
        body.push(0);
        let mut exts = Vec::new();
        push_extension(&mut exts, EXT_SUPPORTED_VERSIONS, &[0x03, 0x04]);
        let mut share = GROUP_X25519.to_be_bytes().to_vec();
        push_vec16(&mut share, &x25519_public_key(&server_secret));
        push_extension(&mut exts, EXT_KEY_SHARE, &share);
        push_vec16(&mut body, &exts);
        let server_hello = hs_wrap(TLS_HS_SERVER_HELLO, &body);
        transcript.extend_from_slice(&server_hello);
        tls_write_raw_record(&mut tcp, TLS_CT_HANDSHAKE, &server_hello)?;
        if !sent_ccs {
            tls_write_raw_record(&mut tcp, TLS_CT_CHANGE_CIPHER_SPEC, &[1])?;
        }

        let schedule = KeySchedule::new(hash, &shared, &transcript);
        let flight_start = transcript.len();

        let mut exts = Vec::new();
        if !negotiated_alpn.is_empty() {
            push_extension(&mut exts, EXT_ALPN, &alpn_extension_body(&negotiated_alpn));
        }
        let mut body = Vec::new();
        push_vec16(&mut body, &exts);
        transcript.extend_from_slice(&hs_wrap(TLS_HS_ENCRYPTED_EXTENSIONS, &body));

        if identity.client_cas.is_some() {
            transcript.extend_from_slice(&CertificateRequest::build());
        }
        transcript.extend_from_slice(&build_certificate(&[], &identity.chain_der));
        let verify = build_certificate_verify(Signer::Server, &identity.key, hash, &transcript)?;
        transcript.extend_from_slice(&verify);
        let mac = finished_mac(hash, &schedule.server_handshake, &transcript);
        transcript.extend_from_slice(&hs_wrap(TLS_HS_FINISHED, &mac));

        let mut write_keys = TrafficKeys::from_secret(&schedule.server_handshake, suite);
        let flight = &transcript[flight_start..];
        tls_write_encrypted(&mut tcp, &mut write_keys, TLS_CT_HANDSHAKE, flight)?;
        let (client_app, server_app) = schedule.application_secrets(&transcript);
        let mut write_keys = TrafficKeys::from_secret(&server_app, suite);

        let mut reader =
            EncryptedHandshakeReader::new(TrafficKeys::from_secret(&schedule.client_handshake, suite));
        let client_leaf = match &identity.client_cas {
            Some(cas) => match authenticate_client(&mut tcp, &mut reader, cas, &mut transcript) {
                Ok(leaf) => Some(leaf),
                Err((alert, error)) => {
                    let alert = [2, alert];
                    let _ = tls_write_encrypted(&mut tcp, &mut write_keys, TLS_CT_ALERT, &alert);
                    drain_and_close(&mut tcp);
                    return Err(error);
                }
            },
            None => None,
        };
        let client_finished = reader.next(&mut tcp)?;
        reader.check_finished(&client_finished, &transcript)?;

        Ok(Self {
            tcp,
            read_keys: TrafficKeys::from_secret(&client_app, suite),
            write_keys,
            negotiated_alpn,
            negotiated_cipher: suite.name().to_string(),
            peer_subject: client_leaf.as_ref().map(X509Cert::label).unwrap_or_default(),
            verified_chain: client_leaf.is_some(),
            read_buf: Vec::new(),
            post_handshake_buf: Vec::new(),
        })
    }

    pub fn write_app_data(&mut self, data: &[u8]) -> Result<(), String> {
        tls_write_encrypted(
            &mut self.tcp,
            &mut self.write_keys,
            TLS_CT_APPLICATION_DATA,
            data,
        )
    }

    /// Reads the next non-empty chunk of application data, or an empty chunk after the peer's
    /// close_notify. A connection that ends without close_notify is an error.
    pub fn read_app_chunk(&mut self) -> Result<Vec<u8>, String> {
        if !self.read_buf.is_empty() {
            return Ok(std::mem::take(&mut self.read_buf));
        }
        loop {
            match tls_read_encrypted(&mut self.tcp, &mut self.read_keys)? {
                (TLS_CT_APPLICATION_DATA, data) if data.is_empty() => {}
                (TLS_CT_APPLICATION_DATA, data) => return Ok(data),
                (TLS_CT_ALERT, alert) if alert.get(1) == Some(&0) => return Ok(Vec::new()),
                (TLS_CT_ALERT, alert) => return Err(describe_alert(&alert)),
                (TLS_CT_HANDSHAKE, payload) => self.handle_post_handshake(&payload)?,
                (other, _) => return Err(format!("unexpected TLS 1.3 inner type {other}")),
            }
        }
    }

    /// Ignores session tickets and applies key updates.
    fn handle_post_handshake(&mut self, payload: &[u8]) -> Result<(), String> {
        self.post_handshake_buf.extend_from_slice(payload);
        while let Some(msg) = take_handshake_message(&mut self.post_handshake_buf)? {
            match (msg[0], &msg[4..]) {
                (TLS_HS_NEW_SESSION_TICKET, _) => {}
                (TLS_HS_KEY_UPDATE, [update_requested @ (0 | 1)]) => {
                    self.read_keys = self.read_keys.next_generation();
                    if *update_requested == 1 {
                        let reply = hs_wrap(TLS_HS_KEY_UPDATE, &[0]);
                        tls_write_encrypted(
                            &mut self.tcp,
                            &mut self.write_keys,
                            TLS_CT_HANDSHAKE,
                            &reply,
                        )?;
                        self.write_keys = self.write_keys.next_generation();
                    }
                }
                (other, _) => {
                    return Err(format!("unexpected post-handshake message {other}"));
                }
            }
        }
        Ok(())
    }

    pub fn negotiated_alpn(&self) -> Option<&str> {
        if self.negotiated_alpn.is_empty() {
            None
        } else {
            Some(self.negotiated_alpn.as_str())
        }
    }

    pub fn close_notify(&mut self) {
        let _ = tls_write_encrypted(&mut self.tcp, &mut self.write_keys, TLS_CT_ALERT, &[1, 0]);
    }

    /// Ends a served connection without losing the last response.
    pub fn finish_serving(mut self) {
        self.close_notify();
        drain_and_close(&mut self.tcp);
    }
}

/// Closing a socket that still has unread data resets it, which can discard our last record.
/// This waits briefly for the peer to close first.
pub fn drain_and_close(tcp: &mut TcpStream) {
    let _ = tcp.shutdown(Shutdown::Write);
    let _ = tcp.set_read_timeout(Some(Duration::from_millis(250)));
    let deadline = Instant::now() + Duration::from_secs(1);
    let mut discard = [0u8; 4096];
    while Instant::now() < deadline && tcp.read(&mut discard).is_ok_and(|received| received > 0) {}
}

impl Read for TlsStream {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        while self.read_buf.is_empty() {
            match self.read_app_chunk() {
                Ok(chunk) if chunk.is_empty() => return Ok(0),
                Ok(chunk) => self.read_buf = chunk,
                Err(e) => return Err(std::io::Error::other(e)),
            }
        }
        let n = buf.len().min(self.read_buf.len());
        buf[..n].copy_from_slice(&self.read_buf[..n]);
        self.read_buf.drain(..n);
        Ok(n)
    }
}

impl Write for TlsStream {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        // RFC 8446 caps record plaintext at 16,384 bytes (leave room for inner content type byte).
        let n = buf.len().min(16_000);
        self.write_app_data(&buf[..n])
            .map_err(std::io::Error::other)?;
        Ok(n)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.tcp.flush()
    }
}

// ============================================================================
// Handle-Based Public API (`clarity:tls` + HTTPS bridge for `clarity:http`)
// ============================================================================

static NEXT_TLS_ID: AtomicI64 = AtomicI64::new(1);
static TLS_CONNS: OnceLock<Mutex<BTreeMap<i64, TlsStream>>> = OnceLock::new();

fn tls_conns() -> &'static Mutex<BTreeMap<i64, TlsStream>> {
    TLS_CONNS.get_or_init(|| Mutex::new(BTreeMap::new()))
}

fn tls_port(port: i64) -> Result<u16, String> {
    u16::try_from(port).map_err(|_| format!("invalid tls port {port}"))
}

fn register_tls_stream(stream: TlsStream) -> i64 {
    let id = NEXT_TLS_ID.fetch_add(1, Ordering::SeqCst);
    tls_conns()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(id, stream);
    id
}

pub fn tls_connect(host: &str, port: i64, alpn: &str) -> Result<i64, String> {
    TlsStream::connect(host, tls_port(port)?, Some(alpn)).map(register_tls_stream)
}

/// Connects with full certificate verification, even on loopback. A blank `ca_pem` selects the
/// operating system's root CAs.
pub fn tls_connect_verified(
    host: &str,
    port: i64,
    alpn: &str,
    ca_pem: &str,
) -> Result<i64, String> {
    TlsStream::connect_verified(host, tls_port(port)?, Some(alpn), Some(ca_pem))
        .map(register_tls_stream)
}

/// Connects with full server verification and presents a client certificate. `client_cert_pem`
/// holds the chain (leaf first) and `client_key_pem` its PKCS#8 or SEC 1 key. When the server
/// rejects the certificate, the first [`tls_recv`] reports its alert.
pub fn tls_connect_mtls(
    host: &str,
    port: i64,
    alpn: &str,
    ca_pem: &str,
    client_cert_pem: &str,
    client_key_pem: &str,
) -> Result<i64, String> {
    let identity = ClientIdentity::from_pem(client_cert_pem, client_key_pem)?;
    let mode = TlsVerifyMode::from_ca_pem(ca_pem);
    let config = TlsClientConfig {
        identity: Some(&identity),
        ..TlsClientConfig::new(Some(alpn), &mode)
    };
    TlsStream::connect_with_config(host, tls_port(port)?, &config).map(register_tls_stream)
}

pub fn tls_send(handle: i64, text: &str) -> Result<i64, String> {
    let mut guard = tls_conns().lock().unwrap_or_else(|e| e.into_inner());
    let stream = guard
        .get_mut(&handle)
        .ok_or_else(|| format!("unknown tls handle {handle}"))?;
    stream.write_app_data(text.as_bytes())?;
    Ok(text.len() as i64)
}

pub fn tls_recv(handle: i64) -> Result<String, String> {
    let mut guard = tls_conns().lock().unwrap_or_else(|e| e.into_inner());
    let stream = guard
        .get_mut(&handle)
        .ok_or_else(|| format!("unknown tls handle {handle}"))?;
    let chunk = stream.read_app_chunk()?;
    Ok(String::from_utf8_lossy(&chunk).into_owned())
}

pub fn tls_close(handle: i64) -> bool {
    let mut guard = tls_conns().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(mut s) = guard.remove(&handle) {
        s.close_notify();
        true
    } else {
        false
    }
}

/// Starts a real RFC 8446 TLS 1.3 loopback TCP server (X25519 + Ed25519 + ChaCha20-Poly1305).
/// For each accepted TLS connection, reads one application message and replies with
/// `response_prefix + received` (or if `response_prefix` starts with `"HTTP/"`, sends it verbatim).
pub fn tls_mock_server_start(
    addr: &str,
    response_prefix: &str,
    max_conns: i64,
) -> Result<String, String> {
    let listener = TcpListener::bind(addr)
        .map_err(|e| format!("failed to bind TLS 1.3 server on {addr}: {e}"))?;
    let local = listener
        .local_addr()
        .map_err(|e| format!("tls local_addr failed: {e}"))?;
    let prefix = response_prefix.to_string();
    let limit = max_conns.max(1) as usize;
    let seed = random_array();
    std::thread::spawn(move || {
        for incoming in listener.incoming().take(limit) {
            let Ok(tcp) = incoming else { break };
            if let Ok(mut tls) = TlsStream::accept(tcp, &seed, "localhost") {
                if let Ok(req) = tls.read_app_chunk() {
                    let reply = if prefix.starts_with("HTTP/") {
                        prefix.as_bytes().to_vec()
                    } else {
                        let mut out = prefix.as_bytes().to_vec();
                        out.extend_from_slice(&req);
                        out
                    };
                    let _ = tls.write_app_data(&reply);
                }
                tls.finish_serving();
            }
        }
    });
    Ok(local.to_string())
}

/// Binds `addr` and serves HTTPS/1.1 from a `clarity:http` router, one request per connection.
fn serve_https(
    router_id: i64,
    addr: &str,
    max_requests: i64,
    identity: ServerIdentity,
) -> Result<String, String> {
    let listener = TcpListener::bind(addr)
        .map_err(|e| format!("failed to bind HTTPS TLS 1.3 server on {addr}: {e}"))?;
    let local = listener
        .local_addr()
        .map_err(|e| format!("https local_addr failed: {e}"))?;
    let limit = max_requests.max(1) as usize;
    std::thread::spawn(move || {
        for incoming in listener.incoming().take(limit) {
            let Ok(tcp) = incoming else { break };
            if let Ok(mut tls) = TlsStream::accept_with_identity(tcp, &identity, Some("http/1.1")) {
                let _ = answer_https_request(&mut tls, router_id);
                tls.finish_serving();
            }
        }
    });
    Ok(format!("https://{local}"))
}

fn answer_https_request(tls: &mut TlsStream, router_id: i64) -> Result<(), String> {
    let mut reader = Http1Reader::new(tls);
    let head = reader.read_head()?;
    let mut request_line = head.start_line.split_whitespace();
    let method = request_line.next().unwrap_or("GET");
    let target = request_line.next().unwrap_or("/");
    let body = match head.framing()? {
        BodyFraming::UntilClose => Vec::new(),
        framing => reader.read_body(framing)?,
    };
    let resp = crate::std_pkgs::http::router_dispatch(
        router_id,
        method,
        target,
        &String::from_utf8_lossy(&body),
    );
    let http_resp = format!(
        "HTTP/1.1 {} OK\r\nContent-Type: {}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
        resp.status,
        resp.content_type,
        resp.body.len(),
        resp.body
    );
    tls.write_app_data(http_resp.as_bytes())
}

/// Starts an HTTPS/1.1 TLS 1.3 server backed by a `clarity:http` router handle.
pub fn https_server_start(
    router_id: i64,
    addr: &str,
    max_requests: i64,
) -> Result<String, String> {
    serve_https(router_id, addr, max_requests, ServerIdentity::self_signed_localhost()?)
}

/// Starts an HTTPS/1.1 TLS 1.3 server that presents `chain_der` (leaf first).
pub fn https_server_start_with_chain(
    router_id: i64,
    addr: &str,
    max_requests: i64,
    chain_der: Vec<Vec<u8>>,
    key_kind_and_seed: CertKey,
    prefer_aes_gcm: bool,
) -> Result<String, String> {
    let identity = ServerIdentity {
        chain_der,
        key: key_kind_and_seed,
        cipher_policy: CipherPolicy::from_prefer_aes_gcm(prefer_aes_gcm),
        client_cas: None,
    };
    serve_https(router_id, addr, max_requests, identity)
}

/// Starts an HTTPS/1.1 server that negotiates only `cipher_suite`: `0x1301`, `0x1302`, or
/// `0x1303`.
pub fn https_server_start_with_cipher(
    router_id: i64,
    addr: &str,
    max_requests: i64,
    chain_der: Vec<Vec<u8>>,
    key: CertKey,
    cipher_suite: u16,
) -> Result<String, String> {
    let identity = ServerIdentity {
        chain_der,
        key,
        cipher_policy: CipherPolicy::only_code(cipher_suite)?,
        client_cas: None,
    };
    serve_https(router_id, addr, max_requests, identity)
}

/// Starts an HTTPS/1.1 server that negotiates only `cipher_suite` and requires every client to
/// present a certificate that chains to `client_ca_der`. Rejected clients count toward
/// `max_requests`.
pub fn https_server_start_mtls(
    router_id: i64,
    addr: &str,
    max_requests: i64,
    server_chain_der: Vec<Vec<u8>>,
    server_key: CertKey,
    client_ca_der: Vec<Vec<u8>>,
    cipher_suite: u16,
) -> Result<String, String> {
    if client_ca_der.is_empty() {
        return Err("mutual TLS requires at least one client CA certificate".to_string());
    }
    let client_cas = client_ca_der
        .iter()
        .map(|der| X509Cert::parse(der))
        .collect::<Result<Vec<_>, _>>()?;
    let identity = ServerIdentity {
        chain_der: server_chain_der,
        key: server_key,
        cipher_policy: CipherPolicy::only_code(cipher_suite)?,
        client_cas: Some(client_cas),
    };
    serve_https(router_id, addr, max_requests, identity)
}

enum BodyFraming {
    Chunked,
    Length(usize),
    UntilClose,
}

struct Http1Head {
    start_line: String,
    /// Names are lowercase.
    headers: Vec<(String, String)>,
}

impl Http1Head {
    fn parse(text: &str) -> Self {
        let mut lines = text.lines();
        Self {
            start_line: lines.next().unwrap_or("").to_string(),
            headers: lines
                .filter_map(|line| line.split_once(':'))
                .map(|(k, v)| (k.trim().to_ascii_lowercase(), v.trim().to_string()))
                .collect(),
        }
    }

    fn status(&self) -> Result<i64, String> {
        self.start_line
            .strip_prefix("HTTP/1.")
            .and_then(|rest| rest.split_whitespace().nth(1))
            .and_then(|code| code.parse().ok())
            .ok_or_else(|| format!("malformed HTTP status line '{}'", self.start_line))
    }

    fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.as_str())
    }

    fn framing(&self) -> Result<BodyFraming, String> {
        if let Some(coding) = self.header("transfer-encoding") {
            return if coding.eq_ignore_ascii_case("chunked") {
                Ok(BodyFraming::Chunked)
            } else {
                Err(format!("unsupported Transfer-Encoding '{coding}'"))
            };
        }
        match self.header("content-length") {
            Some(len) => len
                .parse()
                .map(BodyFraming::Length)
                .map_err(|_| format!("invalid Content-Length '{len}'")),
            None => Ok(BodyFraming::UntilClose),
        }
    }
}

/// A byte stream that reports a clean end as an empty chunk.
trait ChunkSource {
    fn next_chunk(&mut self) -> Result<Vec<u8>, String>;
}

impl ChunkSource for TlsStream {
    fn next_chunk(&mut self) -> Result<Vec<u8>, String> {
        self.read_app_chunk()
    }
}

/// Plain TCP with a limit on the total bytes accepted from the peer.
struct LimitedTcp {
    tcp: TcpStream,
    remaining: usize,
}

impl ChunkSource for LimitedTcp {
    fn next_chunk(&mut self) -> Result<Vec<u8>, String> {
        let mut chunk = vec![0u8; 16_384];
        let len = self
            .tcp
            .read(&mut chunk)
            .map_err(|e| format!("http read failed: {e}"))?;
        self.remaining = self
            .remaining
            .checked_sub(len)
            .ok_or_else(|| "HTTP response is too large".to_string())?;
        chunk.truncate(len);
        Ok(chunk)
    }
}

/// Reads HTTP/1.1 messages and rejects bodies that end early.
struct Http1Reader<'a, S: ChunkSource> {
    source: &'a mut S,
    buf: Vec<u8>,
}

impl<'a, S: ChunkSource> Http1Reader<'a, S> {
    const MAX_HEAD: usize = 256 * 1024;

    fn new(source: &'a mut S) -> Self {
        Self {
            source,
            buf: Vec::new(),
        }
    }

    /// Buffers more data. Returns false after close_notify.
    fn fill(&mut self) -> Result<bool, String> {
        let chunk = self.source.next_chunk()?;
        self.buf.extend_from_slice(&chunk);
        Ok(!chunk.is_empty())
    }

    fn take_until(&mut self, delimiter: &[u8]) -> Result<Vec<u8>, String> {
        let mut searched = 0usize;
        loop {
            let found = self.buf[searched..]
                .windows(delimiter.len())
                .position(|w| w == delimiter);
            if let Some(offset) = found {
                let end = searched + offset;
                let head = self.buf[..end].to_vec();
                self.buf.drain(..end + delimiter.len());
                return Ok(head);
            }
            if self.buf.len() > Self::MAX_HEAD {
                return Err("HTTP message head or chunk line is too large".to_string());
            }
            searched = self.buf.len().saturating_sub(delimiter.len() - 1);
            if !self.fill()? {
                return Err("malformed HTTPS message (connection closed early)".to_string());
            }
        }
    }

    fn take_exact(&mut self, len: usize) -> Result<Vec<u8>, String> {
        while self.buf.len() < len {
            if !self.fill()? {
                return Err(format!(
                    "truncated HTTPS body ({} of {len} bytes received)",
                    self.buf.len()
                ));
            }
        }
        let tail = self.buf.split_off(len);
        Ok(std::mem::replace(&mut self.buf, tail))
    }

    fn read_head(&mut self) -> Result<Http1Head, String> {
        let raw = self.take_until(b"\r\n\r\n")?;
        Ok(Http1Head::parse(&String::from_utf8_lossy(&raw)))
    }

    /// Reads a response head, skipping interim responses such as 103 Early Hints.
    fn read_final_head(&mut self) -> Result<(i64, Http1Head), String> {
        loop {
            let head = self.read_head()?;
            let status = head.status()?;
            if !(100..200).contains(&status) || status == 101 {
                return Ok((status, head));
            }
        }
    }

    fn read_body(&mut self, framing: BodyFraming) -> Result<Vec<u8>, String> {
        match framing {
            BodyFraming::Length(len) => self.take_exact(len),
            BodyFraming::UntilClose => {
                while self.fill()? {}
                Ok(std::mem::take(&mut self.buf))
            }
            BodyFraming::Chunked => {
                let mut body = Vec::new();
                loop {
                    let line = String::from_utf8_lossy(&self.take_until(b"\r\n")?).into_owned();
                    let size_text = line.split(';').next().unwrap_or("").trim();
                    let size = u32::from_str_radix(size_text, 16)
                        .map_err(|_| format!("invalid HTTP chunk size '{size_text}'"))?;
                    if size == 0 {
                        while !self.take_until(b"\r\n")?.is_empty() {} // trailers
                        return Ok(body);
                    }
                    body.extend_from_slice(&self.take_exact(size as usize)?);
                    if self.take_exact(2)? != b"\r\n" {
                        return Err("malformed HTTP chunk terminator".to_string());
                    }
                }
            }
        }
    }
}

/// Largest response accepted over plain HTTP. Public CA CRLs reach tens of megabytes.
const MAX_HTTP_EXCHANGE: usize = 64 * 1024 * 1024;

/// Sends one plain HTTP/1.1 request and returns the status and body. Sends a POST when `post`
/// holds a content type and body, otherwise a GET. Redirects are not followed.
pub(crate) fn http_exchange(
    url: &str,
    post: Option<(&str, &[u8])>,
) -> Result<(i64, Vec<u8>), String> {
    let stripped = url
        .strip_prefix("http://")
        .ok_or_else(|| format!("expected http:// URL, got '{url}'"))?;
    if url.contains(|c: char| c.is_whitespace() || c.is_control()) {
        return Err("URL must not contain spaces or control characters".to_string());
    }
    let (authority, path) = match stripped.split_once('/') {
        Some((authority, rest)) => (authority, format!("/{rest}")),
        None => (stripped, "/".to_string()),
    };
    let (host, port) = split_authority(authority, 80)?;
    let timeout = Duration::from_secs(10);
    let failed = |e: std::io::Error| format!("http request to {authority} failed: {e}");
    let mut connected = Err(format!("http host '{host}' has no address"));
    for addr in (host, port).to_socket_addrs().map_err(failed)? {
        connected = TcpStream::connect_timeout(&addr, timeout).map_err(failed);
        if connected.is_ok() {
            break;
        }
    }
    let mut tcp = connected?;
    let _ = tcp.set_read_timeout(Some(timeout));
    let _ = tcp.set_write_timeout(Some(timeout));

    let method = if post.is_some() { "POST" } else { "GET" };
    let mut request =
        format!("{method} {path} HTTP/1.1\r\nHost: {authority}\r\nConnection: close\r\n");
    if let Some((content_type, body)) = post {
        request += &format!("Content-Type: {content_type}\r\nContent-Length: {}\r\n", body.len());
    }
    let mut message = format!("{request}\r\n").into_bytes();
    message.extend_from_slice(post.map_or(&[], |(_, body)| body));
    tcp.write_all(&message).map_err(failed)?;

    let mut source = LimitedTcp {
        tcp,
        remaining: MAX_HTTP_EXCHANGE,
    };
    let mut reader = Http1Reader::new(&mut source);
    let (status, head) = reader.read_final_head()?;
    Ok((status, reader.read_body(head.framing()?)?))
}

/// Performs an HTTP/1.1 request over TLS 1.3 (`https://host[:port]/path`). Hosts other than
/// loopback are verified against the operating system's root CAs.
pub fn https_fetch_json(
    method: &str,
    url: &str,
    body: &str,
    headers_json: &str,
) -> Result<String, String> {
    let mode = TlsVerifyMode::LoopbackOrSystemCa;
    https_fetch_with_config(method, url, body, headers_json, &https_config(&mode))
}

/// Like [`https_fetch_json`], but verifies every host, including loopback. Uses `ca_pem` when it
/// is not blank, otherwise the operating system's root CAs.
pub fn https_fetch_verified_json(
    method: &str,
    url: &str,
    body: &str,
    headers_json: &str,
    ca_pem: &str,
) -> Result<String, String> {
    let mode = TlsVerifyMode::from_ca_pem(ca_pem);
    https_fetch_with_config(method, url, body, headers_json, &https_config(&mode))
}

/// Like [`https_fetch_verified_json`], and presents a client certificate when the server
/// requests one. `client_cert_pem` holds the chain (leaf first) and `client_key_pem` its PKCS#8
/// or SEC 1 key.
pub fn https_fetch_mtls_json(
    method: &str,
    url: &str,
    body: &str,
    headers_json: &str,
    ca_pem: &str,
    client_cert_pem: &str,
    client_key_pem: &str,
) -> Result<String, String> {
    let identity = ClientIdentity::from_pem(client_cert_pem, client_key_pem)?;
    let mode = TlsVerifyMode::from_ca_pem(ca_pem);
    let config = TlsClientConfig {
        identity: Some(&identity),
        ..https_config(&mode)
    };
    https_fetch_with_config(method, url, body, headers_json, &config)
}

fn https_config(mode: &TlsVerifyMode) -> TlsClientConfig<'_> {
    TlsClientConfig::new(Some("http/1.1"), mode)
}

fn https_fetch_with_config(
    method: &str,
    url: &str,
    body: &str,
    headers_json: &str,
    config: &TlsClientConfig,
) -> Result<String, String> {
    let stripped = url
        .strip_prefix("https://")
        .ok_or_else(|| format!("expected https:// URL, got '{url}'"))?;
    let (authority, path) = match stripped.split_once('/') {
        Some((authority, rest)) => (authority, format!("/{rest}")),
        None => (stripped, "/".to_string()),
    };
    let method = method.to_ascii_uppercase();
    let mut head = vec![
        format!("{method} {path} HTTP/1.1"),
        format!("Host: {authority}"),
        "Connection: close".to_string(),
    ];
    if !headers_json.trim().is_empty()
        && let Ok(JsonValue::Object(hmap)) = crate::lsp::json::parse_json(headers_json)
    {
        for (k, v) in hmap {
            let val = match v {
                JsonValue::String(s) => s,
                other => format_json(&other),
            };
            head.push(format!("{k}: {val}"));
        }
    }
    if !body.is_empty() {
        head.push(format!("Content-Length: {}", body.len()));
    }
    if head.iter().any(|line| line.contains(['\r', '\n'])) {
        return Err("HTTP method, URL, and headers must not contain line breaks".to_string());
    }

    let (host, port) = split_https_authority(authority)?;
    let mut tls = TlsStream::connect_with_config(host, port, config)?;
    let request = format!("{}\r\n\r\n{body}", head.join("\r\n"));
    tls.write_app_data(request.as_bytes())?;

    let mut reader = Http1Reader::new(&mut tls);
    let (status, response) = reader.read_final_head()?;
    let bodiless = method == "HEAD" || matches!(status, 101 | 204 | 304);
    let response_body = if bodiless {
        Vec::new()
    } else {
        reader.read_body(response.framing()?)?
    };
    tls.close_notify();

    let headers = response
        .headers
        .into_iter()
        .map(|(k, v)| (k, JsonValue::String(v)))
        .collect();
    Ok(format_json(&JsonValue::Object(vec![
        ("status".to_string(), JsonValue::Int(status)),
        ("headers".to_string(), JsonValue::Object(headers)),
        (
            "body".to_string(),
            JsonValue::String(String::from_utf8_lossy(&response_body).into_owned()),
        ),
    ])))
}

/// Verifies a PEM certificate chain (leaf first) for `hostname` at the current time. A blank
/// `ca_pem` selects the operating system's root CAs.
pub fn verify_cert_chain_json(
    chain_pem: &str,
    ca_pem: &str,
    hostname: &str,
) -> Result<String, String> {
    let roots = load_root_cas(ca_pem)?;
    verify_x509_chain(&parse_pem_certs(chain_pem)?, &roots, hostname, unix_now())
        .map(|report| report.to_json())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::std_pkgs::test_support::{TempDir, has_openssl, openssl};
    use crate::std_pkgs::x509::{
        CertSpecExt, ExtKeyUsage, mint_x509_v3_ext, pem_encode_cert, pem_encode_pkcs8_ed25519,
        pem_encode_pkcs8_p256,
    };

    #[test]
    fn rfc_vectors_x25519_chacha20_poly1305_hkdf_and_ed25519_match_exactly() {
        // RFC 5869 Appendix A.1 HKDF-SHA256 Test Case 1
        let ikm = [0x0bu8; 22];
        let salt = hex_decode("000102030405060708090a0b0c").unwrap();
        let info = hex_decode("f0f1f2f3f4f5f6f7f8f9").unwrap();
        let prk = hkdf_extract(&salt, &ikm);
        assert_eq!(
            hex_encode(&prk),
            "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
        );
        let okm = hkdf_expand(&prk, &info, 42).unwrap();
        assert_eq!(
            hex_encode(&okm),
            "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"
        );

        // RFC 7748 §6.1 X25519 Diffie-Hellman Test Vector
        let alice_sk: [u8; 32] = hex_decode(
            "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a",
        )
        .unwrap()
        .try_into()
        .unwrap();
        let alice_pk = x25519_public_key(&alice_sk);
        assert_eq!(
            hex_encode(&alice_pk),
            "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
        );
        let bob_sk: [u8; 32] = hex_decode(
            "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb",
        )
        .unwrap()
        .try_into()
        .unwrap();
        let bob_pk = x25519_public_key(&bob_sk);
        assert_eq!(
            hex_encode(&bob_pk),
            "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
        );
        let shared_a = x25519(&alice_sk, &bob_pk);
        let shared_b = x25519(&bob_sk, &alice_pk);
        assert_eq!(shared_a, shared_b);
        assert_eq!(
            hex_encode(&shared_a),
            "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"
        );

        // RFC 8439 §2.8.2 ChaCha20-Poly1305 AEAD Test Vector
        let key: [u8; 32] = hex_decode(
            "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f",
        )
        .unwrap()
        .try_into()
        .unwrap();
        let nonce: [u8; 12] = hex_decode("070000004041424344454647")
            .unwrap()
            .try_into()
            .unwrap();
        let aad = hex_decode("50515253c0c1c2c3c4c5c6c7").unwrap();
        let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
        let sealed = chacha20_poly1305_seal(&key, &nonce, &aad, pt);
        assert_eq!(
            hex_encode(&sealed[sealed.len() - 16..]),
            "1ae10b594f09e26a7e902ecbd0600691"
        );
        let opened = chacha20_poly1305_open(&key, &nonce, &aad, &sealed).unwrap();
        assert_eq!(opened, pt);

        // RFC 8032 §7.1 Ed25519 Test Vector 1 (empty message)
        let ed_seed: [u8; 32] = hex_decode(
            "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        )
        .unwrap()
        .try_into()
        .unwrap();
        let ed_pk = ed25519_public_key(&ed_seed);
        assert_eq!(
            hex_encode(&ed_pk),
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
        );
        let ed_sig = ed25519_sign(&ed_seed, b"");
        assert_eq!(
            hex_encode(&ed_sig),
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        );
        assert!(ed25519_verify(&ed_pk, b"", &ed_sig));
    }

    const CA_SECRET: [u8; 32] = [41; 32];
    const INTERMEDIATE_SECRET: [u8; 32] = [42; 32];
    const LEAF_SECRET: [u8; 32] = [43; 32];

    /// A P-256 root PEM and the leaf-first chain it anchors, valid for localhost.
    fn p256_test_pki() -> (String, Vec<Vec<u8>>) {
        let now = unix_now();
        let spec = |subject: &str, issuer: &str, is_ca: bool| CertSpec {
            subject_cn: subject.to_string(),
            issuer_cn: issuer.to_string(),
            serial: 1,
            not_before_unix: now - 3600,
            not_after_unix: now + 86_400,
            is_ca,
            path_len: None,
            san_dns: if is_ca { Vec::new() } else { vec!["localhost".to_string()] },
            san_ips: Vec::new(),
        };
        let mint = crate::std_pkgs::x509::mint_x509_v3_p256;
        let root = mint(&spec("Root", "Root", true), &CA_SECRET, &CA_SECRET).unwrap();
        let intermediate =
            mint(&spec("Mid", "Root", true), &INTERMEDIATE_SECRET, &CA_SECRET).unwrap();
        let leaf = mint(&spec("Leaf", "Mid", false), &LEAF_SECRET, &INTERMEDIATE_SECRET).unwrap();
        (
            crate::std_pkgs::x509::pem_encode_cert(&root),
            vec![leaf, intermediate],
        )
    }

    /// Accepts one connection, echoes one message, and returns the port.
    fn echo_server(identity: ServerIdentity) -> u16 {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        std::thread::spawn(move || {
            let (tcp, _) = listener.accept().unwrap();
            if let Ok(mut tls) = TlsStream::accept_with_identity(tcp, &identity, None) {
                let msg = tls.read_app_chunk().unwrap_or_default();
                let _ = tls.write_app_data(&msg);
                tls.finish_serving();
            }
        });
        port
    }

    fn p256_identity(chain_der: Vec<Vec<u8>>, secret: [u8; 32], prefer_aes_gcm: bool) -> ServerIdentity {
        ServerIdentity {
            chain_der,
            key: CertKey::P256(secret),
            cipher_policy: CipherPolicy::from_prefer_aes_gcm(prefer_aes_gcm),
            client_cas: None,
        }
    }

    #[test]
    fn verified_handshake_negotiates_both_cipher_suites() {
        let (ca_pem, chain) = p256_test_pki();
        for (prefer_aes_gcm, cipher) in [
            (true, "TLS_AES_128_GCM_SHA256"),
            (false, "TLS_CHACHA20_POLY1305_SHA256"),
        ] {
            let port = echo_server(p256_identity(chain.clone(), LEAF_SECRET, prefer_aes_gcm));
            let mut tls =
                TlsStream::connect_verified("localhost", port, Some("h2"), Some(&ca_pem)).unwrap();
            assert_eq!(tls.negotiated_cipher, cipher);
            assert_eq!(tls.negotiated_alpn(), Some("h2"));
            assert_eq!(tls.peer_subject, "Leaf");
            assert!(tls.verified_chain);
            tls.write_app_data(b"ping").unwrap();
            assert_eq!(tls.read_app_chunk().unwrap(), b"ping");
        }
    }

    #[test]
    fn verified_connections_reject_untrusted_servers_even_on_loopback() {
        let (ca_pem, chain) = p256_test_pki();
        let connect = |identity: ServerIdentity, host: &str, ca: Option<&str>| {
            TlsStream::connect_verified(host, echo_server(identity), None, ca)
                .err()
                .expect("connection must be rejected")
        };
        let identity = || p256_identity(chain.clone(), LEAF_SECRET, false);
        // The certificate covers localhost, not 127.0.0.1.
        let error = connect(identity(), "127.0.0.1", Some(&ca_pem));
        assert!(error.contains("not valid for hostname"), "{error}");
        let other_ca = ServerIdentity::self_signed(&[9; 32], "localhost").unwrap();
        let other_pem = crate::std_pkgs::x509::pem_encode_cert(&other_ca.chain_der[0]);
        let error = connect(identity(), "localhost", Some(&other_pem));
        assert!(error.contains("not anchored"), "{error}");
        let error = connect(other_ca, "localhost", Some(&ca_pem));
        assert!(error.contains("not anchored"), "{error}");
        assert!(TlsStream::connect_verified("localhost", 1, None, Some("junk")).is_err());
    }

    #[test]
    fn loopback_mode_still_requires_the_certificate_private_key() {
        let (_, chain) = p256_test_pki();
        let port = echo_server(p256_identity(chain.clone(), LEAF_SECRET, false));
        let tls = TlsStream::connect("127.0.0.1", port, None).unwrap();
        assert!(!tls.verified_chain);

        let port = echo_server(p256_identity(chain.clone(), [99; 32], false));
        let error = TlsStream::connect("127.0.0.1", port, None).err().unwrap();
        assert!(error.contains("CertificateVerify failed"), "{error}");

        // A Finished message in place of CertificateVerify is rejected.
        let leaf = X509Cert::parse(&chain[0]).unwrap();
        let finished = hs_wrap(TLS_HS_FINISHED, &[0; 32]);
        let hash = TranscriptHash::Sha256;
        assert!(check_certificate_verify(&finished, &leaf, Signer::Server, hash, b"").is_err());
    }

    #[test]
    fn hello_retry_request_selects_p256_and_carries_the_cookie() {
        let session_id = [5u8; 32];
        let build = |random: &[u8], key_share: &[u8]| {
            let mut body = vec![3, 3];
            body.extend_from_slice(random);
            body.push(32);
            body.extend_from_slice(&session_id);
            body.extend_from_slice(&[0x13, 0x01, 0]);
            let mut exts = Vec::new();
            push_extension(&mut exts, EXT_SUPPORTED_VERSIONS, &[3, 4]);
            push_extension(&mut exts, EXT_KEY_SHARE, key_share);
            push_extension(&mut exts, EXT_COOKIE, &[0, 2, 7, 7]);
            push_vec16(&mut body, &exts);
            hs_wrap(TLS_HS_SERVER_HELLO, &body)
        };
        // RFC 8446 §4.1.3 fixes this value.
        let retry_random =
            hex_decode("cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c").unwrap();
        let parsed = parse_server_hello(&build(&retry_random, &[0, 0x17]), &session_id).unwrap();
        let ServerHelloKind::Retry { group, cookie } = parsed.kind else {
            panic!("expected a HelloRetryRequest");
        };
        assert_eq!(group, Some(GROUP_SECP256R1));
        let identity = ClientHelloIdentity {
            random: [1; 32],
            session_id,
            host: "localhost",
            alpn: None,
            cipher_suites: &CipherSuite::ALL,
        };
        let share = ClientKeyShare::generate(GROUP_SECP256R1).unwrap();
        let retry = identity.build(&share, cookie.as_deref()).unwrap();
        assert!(retry.ends_with(&[0, 0x2c, 0, 4, 0, 2, 7, 7]), "cookie is echoed");

        let accepted = build(&[1; 32], &[0, 0x1d, 0, 1, 9]);
        let parsed = parse_server_hello(&accepted, &session_id).unwrap();
        assert!(matches!(parsed.kind, ServerHelloKind::Accepted { group: GROUP_X25519, .. }));
        assert!(parse_server_hello(&accepted, &[6; 32]).is_err(), "wrong session id echo");
    }

    #[test]
    fn https_fetch_handles_chunked_interim_and_truncated_responses() {
        let fetch = |response: &str| {
            let addr = tls_mock_server_start("127.0.0.1:0", response, 1).unwrap();
            https_fetch_json("GET", &format!("https://{addr}/"), "", "{}")
        };
        let chunked = fetch(
            "HTTP/1.1 103 Early Hints\r\nLink: </a>\r\n\r\nHTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5;x=1\r\nhello\r\n6\r\n world\r\n0\r\nTrailer: t\r\n\r\n",
        )
        .unwrap();
        assert!(chunked.contains("\"status\":200"), "{chunked}");
        assert!(chunked.contains("\"body\":\"hello world\""), "{chunked}");
        let until_close = fetch("HTTP/1.1 200 OK\r\n\r\nplain").unwrap();
        assert!(until_close.contains("\"body\":\"plain\""), "{until_close}");
        for truncated in [
            "HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nshort",
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n9\r\nshort",
        ] {
            assert!(fetch(truncated).is_err());
        }
        assert!(https_fetch_json("GET", "https://localhost/\r\nX: y", "", "").is_err());
    }

    #[test]
    fn https_fetch_verified_serves_a_ca_signed_router() {
        let (ca_pem, chain) = p256_test_pki();
        let router = crate::std_pkgs::http::router_new();
        crate::std_pkgs::http::router_add(router, "POST", "/len", 200, "text/plain", "{{body}}");
        let key = CertKey::P256(LEAF_SECRET);
        let url =
            https_server_start_with_chain(router, "127.0.0.1:0", 2, chain.clone(), key, true).unwrap();
        let url = url.replace("127.0.0.1", "localhost");
        // The body spans several TLS records.
        let body = "b".repeat(40_000);
        let resp =
            https_fetch_verified_json("POST", &format!("{url}/len"), &body, "{}", &ca_pem).unwrap();
        assert!(resp.contains(&body), "body must round-trip");
        // A blank CA selects the system roots, which never include this test root.
        assert!(https_fetch_verified_json("GET", &format!("{url}/"), "", "{}", "").is_err());
        crate::std_pkgs::http::router_close(router);

        let chain_pem: String = chain
            .iter()
            .map(|der| crate::std_pkgs::x509::pem_encode_cert(der))
            .collect();
        let report = verify_cert_chain_json(&chain_pem, &ca_pem, "localhost").unwrap();
        assert!(report.contains("\"valid\":true"), "{report}");
        assert!(verify_cert_chain_json(&chain_pem, &ca_pem, "example.com").is_err());
    }

    #[test]
    fn https_authority_parsing_covers_ports_and_ipv6() {
        assert_eq!(split_https_authority("a.test"), Ok(("a.test", 443)));
        assert_eq!(split_https_authority("a.test:8443"), Ok(("a.test", 8443)));
        assert_eq!(split_https_authority("[::1]:8443"), Ok(("::1", 8443)));
        for invalid in ["", ":1", "a.test:x", "a.test:70000", "[::1", "::1"] {
            assert!(split_https_authority(invalid).is_err(), "{invalid}");
        }
    }

    #[test]
    fn hkdf_sha384_matches_openssl() {
        // `openssl kdf` HKDF and TLS13-KDF with SHA384. RFC 5869 has no SHA-384 vectors.
        let salt = hex_decode("000102030405060708090a0b0c").unwrap();
        let info = hex_decode("f0f1f2f3f4f5f6f7f8f9").unwrap();
        let prk = hkdf_extract_sha384(&salt, &[0x0b; 22]);
        assert_eq!(
            hex_encode(&prk),
            "704b39990779ce1dc548052c7dc39f303570dd13fb39f7acc564680bef80e8dec70ee9a7e1f3e293ef68eceb072a5ade"
        );
        // 100 bytes span three HMAC blocks.
        assert_eq!(
            hex_encode(&hkdf_expand_sha384(&prk, &info, 100).unwrap()),
            "9b5097a86038b805309076a44b3a9f38063e25b516dcbf369f394cfab43685f748b6457763e4f0204fc5d95d1da3e62587b22eb8943d0fab6bb631a2fe9df1a68c6ce5d56116a52005b3f122b88b39b7251fcd6c44d3ef25f20ed96802bf1b2c1d98bf74"
        );
        assert!(hkdf_expand_sha384(&prk, &info, 255 * 48 + 1).is_err());
        assert_eq!(
            hex_encode(&hkdf_expand_label_sha384(&[0x5a; 48], b"key", b"", 32)),
            "938c2ec11456a51dfa90b9e0a819f6c08221f6613deea50584d3b7b1bd5bef4b"
        );
    }

    /// Loopback PKI for mutual TLS: one CA that issues the server and client certificates.
    struct MtlsPki {
        ca_der: Vec<u8>,
        server_der: Vec<u8>,
    }

    impl MtlsPki {
        fn new() -> Self {
            let ca = CertKey::P256(CA_SECRET);
            let name = "mTLS CA";
            let ca_der =
                mint_x509_v3_ext(&Self::spec(name, true), &CertSpecExt::default(), &ca, &ca);
            Self {
                ca_der: ca_der.unwrap(),
                server_der: Self::issue(
                    &Self::spec("localhost", false),
                    ExtKeyUsage::ServerAuth,
                    &CertKey::P256(LEAF_SECRET),
                    &ca,
                ),
            }
        }

        fn spec(subject: &str, is_ca: bool) -> CertSpec {
            let now = unix_now();
            CertSpec {
                subject_cn: subject.to_string(),
                issuer_cn: "mTLS CA".to_string(),
                serial: 5,
                not_before_unix: now - 3600,
                not_after_unix: now + 86_400,
                is_ca,
                path_len: None,
                san_dns: if is_ca { Vec::new() } else { vec![subject.to_string()] },
                san_ips: Vec::new(),
            }
        }

        fn issue(spec: &CertSpec, usage: ExtKeyUsage, key: &CertKey, ca: &CertKey) -> Vec<u8> {
            let ext = CertSpecExt {
                ext_key_usage: Some(usage),
                ..CertSpecExt::default()
            };
            mint_x509_v3_ext(spec, &ext, key, ca).unwrap()
        }

        fn ca_pem(&self) -> String {
            pem_encode_cert(&self.ca_der)
        }

        fn client(&self, key: CertKey) -> ClientIdentity {
            let ca = CertKey::P256(CA_SECRET);
            let spec = Self::spec("client-1", false);
            let der = Self::issue(&spec, ExtKeyUsage::ClientAuth, &key, &ca);
            ClientIdentity::new(vec![der], key).unwrap()
        }

        fn server(&self, suite: CipherSuite) -> ServerIdentity {
            ServerIdentity {
                chain_der: vec![self.server_der.clone()],
                key: CertKey::P256(LEAF_SECRET),
                cipher_policy: CipherPolicy::Only(suite),
                client_cas: Some(vec![X509Cert::parse(&self.ca_der).unwrap()]),
            }
        }

        /// Runs one connection. The server greets its client by certificate name. Returns what
        /// the client read and what the server concluded.
        fn exchange(
            &self,
            suite: CipherSuite,
            client: Option<&ClientIdentity>,
        ) -> (Result<String, String>, Result<(), String>) {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let port = listener.local_addr().unwrap().port();
            let identity = self.server(suite);
            let server = std::thread::spawn(move || {
                let (tcp, _) = listener.accept().unwrap();
                let mut tls = TlsStream::accept_with_identity(tcp, &identity, None)?;
                assert!(tls.verified_chain);
                let greeting = format!("hello {}", tls.peer_subject);
                tls.write_app_data(greeting.as_bytes())?;
                tls.finish_serving();
                Ok(())
            });
            let mode = TlsVerifyMode::CustomCaPem(self.ca_pem());
            let config = TlsClientConfig {
                identity: client,
                ..TlsClientConfig::new(None, &mode)
            };
            let received = TlsStream::connect_with_config("localhost", port, &config)
                .and_then(|mut tls| {
                    assert_eq!(tls.negotiated_cipher, suite.name());
                    tls.read_app_chunk()
                })
                .map(|chunk| String::from_utf8(chunk).unwrap());
            (received, server.join().unwrap())
        }
    }

    fn client_keys() -> [CertKey; 2] {
        [CertKey::P256([71; 32]), CertKey::Ed25519([72; 32])]
    }

    #[test]
    fn mutual_tls_authenticates_the_client_under_every_suite() {
        let pki = MtlsPki::new();
        for suite in CipherSuite::ALL {
            for key in client_keys() {
                let (received, served) = pki.exchange(suite, Some(&pki.client(key)));
                assert_eq!(received.as_deref(), Ok("hello client-1"));
                assert_eq!(served, Ok(()));
            }
        }
    }

    #[test]
    fn mutual_tls_rejects_missing_untrusted_and_forged_clients() {
        let pki = MtlsPki::new();
        let reject = |client: Option<&ClientIdentity>, alert: &str, reason: &str| {
            let (received, served) = pki.exchange(CipherSuite::Aes256GcmSha384, client);
            let (alerted, error) = (received.unwrap_err(), served.unwrap_err());
            assert!(alerted.contains(alert), "expected '{alert}', got '{alerted}'");
            assert!(error.contains(reason), "expected '{reason}', got '{error}'");
        };
        reject(None, "certificate_required", "sent no certificate");

        let [key, _] = client_keys();
        let ca = CertKey::P256(CA_SECRET);
        let spec = MtlsPki::spec("client-1", false);
        let identity = |spec: &CertSpec, usage, issuer: &CertKey| ClientIdentity {
            chain_der: vec![MtlsPki::issue(spec, usage, &key, issuer)],
            key: key.clone(),
        };
        let client_auth = ExtKeyUsage::ClientAuth;
        let wrong_issuer = identity(&spec, client_auth, &CertKey::P256([73; 32]));
        reject(Some(&wrong_issuer), "bad_certificate", "signature verification failed");
        let unknown_issuer = CertSpec {
            issuer_cn: "Other CA".to_string(),
            ..spec.clone()
        };
        let unknown_issuer = identity(&unknown_issuer, client_auth, &ca);
        reject(Some(&unknown_issuer), "bad_certificate", "not anchored");
        let expired = CertSpec {
            not_after_unix: unix_now() - 60,
            ..spec.clone()
        };
        reject(Some(&identity(&expired, client_auth, &ca)), "bad_certificate", "expired");
        let server_only = identity(&spec, ExtKeyUsage::ServerAuth, &ca);
        reject(Some(&server_only), "bad_certificate", "client authentication");

        // A stolen certificate without its private key.
        let forged = ClientIdentity {
            key: CertKey::P256([74; 32]),
            ..identity(&spec, client_auth, &ca)
        };
        reject(Some(&forged), "decrypt_error", "CertificateVerify failed");
        assert!(ClientIdentity::new(forged.chain_der, forged.key).is_err());
    }

    #[test]
    fn certificate_verify_signatures_do_not_transfer_between_roles_or_transcripts() {
        let pki = MtlsPki::new();
        for key in client_keys() {
            let client = pki.client(key);
            let leaf = X509Cert::parse(&client.chain_der[0]).unwrap();
            let hash = TranscriptHash::Sha384;
            let msg =
                build_certificate_verify(Signer::Client, &client.key, hash, b"transcript").unwrap();
            let check = |signer, transcript: &[u8]| {
                check_certificate_verify(&msg, &leaf, signer, hash, transcript)
            };
            check(Signer::Client, b"transcript").unwrap();
            assert!(check(Signer::Server, b"transcript").is_err());
            assert!(check(Signer::Client, b"other").is_err());
        }
    }

    #[test]
    fn https_mtls_api_serves_authenticated_clients_only() {
        let pki = MtlsPki::new();
        let router = crate::std_pkgs::http::router_new();
        crate::std_pkgs::http::router_add(router, "GET", "/me", 200, "text/plain", "private");
        let start = |cas: Vec<Vec<u8>>, suite| {
            let (chain, key) = (vec![pki.server_der.clone()], CertKey::P256(LEAF_SECRET));
            https_server_start_mtls(router, "127.0.0.1:0", 3, chain, key, cas, suite)
                .map(|url| url.replace("127.0.0.1", "localhost") + "/me")
        };
        let [key, _] = client_keys();
        let CertKey::P256(secret) = &key else {
            panic!("expected a P-256 key");
        };
        let key_pem = pem_encode_pkcs8_p256(secret);
        let cert_pem = pem_encode_cert(&pki.client(key.clone()).chain_der[0]);
        let ca_pem = pki.ca_pem();
        for suite in [0x1301, 0x1302, 0x1303] {
            let url = start(vec![pki.ca_der.clone()], suite).unwrap();
            let fetch = || {
                https_fetch_mtls_json("GET", &url, "", "{}", &ca_pem, &cert_pem, &key_pem).unwrap()
            };
            assert!(fetch().contains("\"body\":\"private\""));
            let error = https_fetch_verified_json("GET", &url, "", "{}", &ca_pem).unwrap_err();
            assert!(error.contains("certificate_required"), "{error}");
            // The server keeps serving after it rejects a client.
            assert!(fetch().contains("\"status\":200"));
        }

        let url = start(vec![pki.ca_der.clone()], 0x1302).unwrap();
        let (_, authority) = url.split_once("//").unwrap();
        let (_, port) = split_https_authority(authority.trim_end_matches("/me")).unwrap();
        let connect = |key_pem: &str| {
            tls_connect_mtls("localhost", port.into(), "http/1.1", &ca_pem, &cert_pem, key_pem)
        };
        let handle = connect(&key_pem).unwrap();
        tls_send(handle, "GET /me HTTP/1.1\r\n\r\n").unwrap();
        assert!(tls_recv(handle).unwrap().ends_with("private"));
        assert!(tls_close(handle));
        let error = connect(&pem_encode_pkcs8_p256(&[75; 32])).unwrap_err();
        assert!(error.contains("does not match the client certificate"), "{error}");

        assert!(start(Vec::new(), 0x1302).unwrap_err().contains("at least one client CA"));
        assert!(start(vec![pki.ca_der.clone()], 0x1304).unwrap_err().contains("0x1304"));
        crate::std_pkgs::http::router_close(router);
    }

    #[test]
    fn a_server_limited_to_one_suite_refuses_other_clients() {
        let (ca_pem, chain) = p256_test_pki();
        let mode = TlsVerifyMode::CustomCaPem(ca_pem);
        for required in CipherSuite::ALL {
            for offered in CipherSuite::ALL {
                let port = echo_server(ServerIdentity {
                    cipher_policy: CipherPolicy::Only(required),
                    ..p256_identity(chain.clone(), LEAF_SECRET, false)
                });
                let config = TlsClientConfig {
                    cipher_suites: &[offered],
                    ..TlsClientConfig::new(None, &mode)
                };
                let result = TlsStream::connect_with_config("localhost", port, &config);
                if offered == required {
                    assert_eq!(result.unwrap().negotiated_cipher, required.name());
                } else {
                    let error = result.err().unwrap();
                    assert!(error.contains("handshake_failure"), "{error}");
                }
            }
        }
    }

    #[test]
    fn key_updates_rotate_both_directions_under_every_suite() {
        let (ca_pem, chain) = p256_test_pki();
        let mode = TlsVerifyMode::CustomCaPem(ca_pem);
        for suite in CipherSuite::ALL {
            let port = echo_server(p256_identity(chain.clone(), LEAF_SECRET, false));
            let config = TlsClientConfig {
                cipher_suites: &[suite],
                ..TlsClientConfig::new(None, &mode)
            };
            let mut tls = TlsStream::connect_with_config("localhost", port, &config).unwrap();
            let request = hs_wrap(TLS_HS_KEY_UPDATE, &[1]);
            tls_write_encrypted(&mut tls.tcp, &mut tls.write_keys, TLS_CT_HANDSHAKE, &request)
                .unwrap();
            tls.write_keys = tls.write_keys.next_generation();
            let first_read_secret = tls.read_keys.secret.clone();
            tls.write_app_data(b"after update").unwrap();
            assert_eq!(tls.read_app_chunk().unwrap(), b"after update");
            assert_ne!(tls.read_keys.secret, first_read_secret, "the server rotated its keys too");
        }
    }

    /// An `openssl s_server -www` process that is stopped when dropped.
    struct OpensslServer {
        child: std::process::Child,
        port: u16,
    }

    impl OpensslServer {
        fn start(args: &[&str]) -> Self {
            use std::io::{BufRead, BufReader};
            use std::process::{Command, Stdio};
            let mut child = Command::new("openssl")
                .args(["s_server", "-accept", "127.0.0.1:0", "-tls1_3", "-www"])
                .args(args)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .unwrap();
            let port = BufReader::new(child.stdout.take().unwrap())
                .lines()
                .map_while(Result::ok)
                .find_map(|line| line.strip_prefix("ACCEPT ")?.rsplit(':').next()?.parse().ok())
                .expect("s_server reports its port");
            Self { child, port }
        }
    }

    impl Drop for OpensslServer {
        fn drop(&mut self) {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }

    #[test]
    fn openssl_server_accepts_our_client_with_retry_and_client_certificates() {
        if !has_openssl() {
            return;
        }
        let pki = MtlsPki::new();
        let dir = TempDir::new();
        let ca = dir.write("ca.pem", pki.ca_pem());
        let cert = dir.write("server.pem", pem_encode_cert(&pki.server_der));
        let key = dir.write("server.key", pem_encode_pkcs8_p256(&LEAF_SECRET));
        let mode = TlsVerifyMode::CustomCaPem(pki.ca_pem());
        let get = |port, identity: Option<&ClientIdentity>| -> Result<(String, String), String> {
            let config = TlsClientConfig {
                identity,
                ..TlsClientConfig::new(None, &mode)
            };
            let mut tls = TlsStream::connect_with_config("localhost", port, &config)?;
            tls.write_app_data(b"GET / HTTP/1.0\r\n\r\n")?;
            let mut page = Vec::new();
            loop {
                match tls.read_app_chunk()? {
                    chunk if chunk.is_empty() => break,
                    chunk => page.extend_from_slice(&chunk),
                }
            }
            Ok((tls.negotiated_cipher.clone(), String::from_utf8_lossy(&page).into_owned()))
        };
        for suite in CipherSuite::ALL {
            // Our client offers an X25519 share, so a P-256 server must send HelloRetryRequest.
            for group in ["X25519", "P-256"] {
                let server = OpensslServer::start(&[
                    "-cert", &cert, "-key", &key, "-ciphersuites", suite.name(), "-groups", group,
                ]);
                let (cipher, page) = get(server.port, None).unwrap();
                assert_eq!(cipher, suite.name());
                assert!(page.contains(suite.name()), "{page}");
            }
            let server = OpensslServer::start(&[
                "-cert", &cert, "-key", &key, "-ciphersuites", suite.name(),
                "-Verify", "1", "-verify_return_error", "-CAfile", &ca,
            ]);
            for key in client_keys() {
                let (_, page) = get(server.port, Some(&pki.client(key))).unwrap();
                assert!(page.contains("client-1"), "OpenSSL shows the client certificate: {page}");
            }
            let error = get(server.port, None).unwrap_err();
            assert!(error.contains("certificate_required"), "{error}");
        }
    }

    #[test]
    fn openssl_client_authenticates_to_our_mtls_server() {
        if !has_openssl() {
            return;
        }
        let pki = MtlsPki::new();
        let dir = TempDir::new();
        let ca = dir.write("ca.pem", pki.ca_pem());
        let router = crate::std_pkgs::http::router_new();
        crate::std_pkgs::http::router_add(router, "GET", "/", 200, "text/plain", "private page");
        for suite in CipherSuite::ALL {
            let url = https_server_start_mtls(
                router,
                "127.0.0.1:0",
                3,
                vec![pki.server_der.clone()],
                CertKey::P256(LEAF_SECRET),
                vec![pki.ca_der.clone()],
                suite.code(),
            )
            .unwrap();
            let address = url.strip_prefix("https://").unwrap();
            let connect = |credentials: &[&str]| {
                let mut args = vec![
                    "s_client", "-connect", address, "-servername", "localhost", "-tls1_3",
                    "-CAfile", &ca, "-verify_return_error", "-ign_eof",
                ];
                args.extend_from_slice(credentials);
                openssl(&args, "GET / HTTP/1.1\r\nHost: localhost\r\n\r\n").1
            };
            for key in client_keys() {
                let key_pem = match &key {
                    CertKey::P256(secret) => pem_encode_pkcs8_p256(secret),
                    CertKey::Ed25519(seed) => pem_encode_pkcs8_ed25519(seed),
                };
                let cert = dir.write("client.pem", pem_encode_cert(&pki.client(key).chain_der[0]));
                let key = dir.write("client.key", key_pem);
                let output = connect(&["-cert", &cert, "-key", &key]);
                assert!(output.contains("private page"), "{output}");
                assert!(output.contains(suite.name()), "{output}");
                assert!(output.contains("Verify return code: 0 (ok)"), "{output}");
            }
            let output = connect(&[]);
            assert!(!output.contains("private page"), "{output}");
            assert!(output.contains("certificate required"), "{output}");
        }
        crate::std_pkgs::http::router_close(router);
    }

    #[test]
    fn public_sites_negotiate_aes_256_gcm_sha384() {
        let mode = TlsVerifyMode::StrictSystemCa;
        let config = TlsClientConfig {
            cipher_suites: &[CipherSuite::Aes256GcmSha384],
            ..TlsClientConfig::new(Some("http/1.1"), &mode)
        };
        let mut reachable = Vec::new();
        for host in ["www.cloudflare.com", "www.google.com", "github.com"] {
            let Some(addr) = (host, 443).to_socket_addrs().ok().and_then(|mut a| a.next()) else {
                continue;
            };
            if TcpStream::connect_timeout(&addr, Duration::from_secs(3)).is_err() {
                continue;
            }
            let result = TlsStream::connect_with_config(host, 443, &config).and_then(|mut tls| {
                let request =
                    format!("HEAD / HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n");
                tls.write_app_data(request.as_bytes())?;
                let reply = String::from_utf8_lossy(&tls.read_app_chunk()?).into_owned();
                let status = reply.lines().next().unwrap_or_default().to_string();
                Ok((tls.negotiated_cipher.clone(), tls.verified_chain, status))
            });
            println!("{host}: {result:?}");
            reachable.push(result);
        }
        if reachable.is_empty() {
            eprintln!("skipped: no public HTTPS site is reachable");
            return;
        }
        assert!(reachable.iter().flatten().any(|(cipher, verified, status)| {
            cipher == "TLS_AES_256_GCM_SHA384" && *verified && status.starts_with("HTTP/1.1 ")
        }));
    }
}
