//! Pure-Rust, zero-dependency, `#![forbid(unsafe_code)]` public-key infrastructure engine used by
//! Clarity's TLS 1.3 stack (`clarity:tls`):
//! - AES-128-GCM and AES-256-GCM AEADs (FIPS 197 + NIST SP 800-38D), bitsliced so that no memory
//!   index or branch depends on a key or plaintext
//! - SHA-384 / HMAC-SHA384 (FIPS 180-4, RFC 2104)
//! - RSA PKCS#1 v1.5 and RSA-PSS verification (RFC 8017) over an arbitrary-precision integer
//! - ECDSA P-256 sign/verify, ECDSA P-384 verify, and P-256 ECDH (FIPS 186-4, RFC 6979, SEC 1)
//! - X.509 v3 DER parsing, PEM loading, hostname matching, and chain verification
//!   (RFC 5280, RFC 6125), for servers and for mutual-TLS clients
//! - Certificate revocation through CRLs (RFC 5280) and OCSP (RFC 6960)
//! - PKCS#8 and SEC 1 private keys in PEM (RFC 5958, RFC 5915, RFC 8410)
//! - A deterministic X.509 v3 certificate minter for TLS servers and offline tests

use std::cmp::Ordering;
use std::net::IpAddr;
use std::sync::OnceLock;

use crate::lsp::json::JsonValue;
use crate::std_pkgs::json::format_json;
use crate::std_pkgs::tls::{
    ct_eq, ed25519_public_key, ed25519_sign, ed25519_verify, http_exchange, sha512_bytes,
    sha512_core, unix_now,
};
use crate::std_pkgs::{
    base64_decode, base64_encode, hex_decode, hex_encode, hmac_sha256_bytes, sha256_bytes,
};

// ============================================================================
// Bitsliced AES-128 / AES-256 (FIPS 197) + GCM (NIST SP 800-38D)
// ============================================================================

/// Eight AES blocks, encrypted together. Plane `b` holds bit `b` of all 128 state bytes: bit
/// `16 * block + byte` of the plane belongs to that block's byte in FIPS 197 column-major order.
type AesPlanes = [u128; 8];

const AES_BATCH_BYTES: usize = 128;

/// Transposes an 8x8 bit matrix, moving bit `8 * i + j` to `8 * j + i`.
fn transpose_bits(mut x: u64) -> u64 {
    for (shift, mask) in [
        (7, 0x00aa_00aa_00aa_00aa),
        (14, 0x0000_cccc_0000_cccc),
        (28, 0x0000_0000_f0f0_f0f0),
    ] {
        let swap = (x ^ (x >> shift)) & mask;
        x ^= swap ^ (swap << shift);
    }
    x
}

fn aes_bitslice(blocks: &[u8; AES_BATCH_BYTES]) -> AesPlanes {
    let mut planes = [0u128; 8];
    for (group, bytes) in blocks.chunks_exact(8).enumerate() {
        let packed = bytes.iter().rev().fold(0u64, |acc, &b| (acc << 8) | b as u64);
        for (plane, bits) in planes.iter_mut().zip(transpose_bits(packed).to_le_bytes()) {
            *plane |= (bits as u128) << (8 * group);
        }
    }
    planes
}

fn aes_unbitslice(planes: &AesPlanes) -> [u8; AES_BATCH_BYTES] {
    let mut blocks = [0u8; AES_BATCH_BYTES];
    for (group, bytes) in blocks.chunks_exact_mut(8).enumerate() {
        let packed: [u8; 8] = std::array::from_fn(|bit| (planes[bit] >> (8 * group)) as u8);
        bytes.copy_from_slice(&transpose_bits(u64::from_le_bytes(packed)).to_le_bytes());
    }
    blocks
}

/// The AES S-box on 128 bytes at once: the 113-gate Boyar-Peralta boolean circuit
/// ("A depth-16 circuit for the AES S-box", 2011). Names follow the paper.
fn aes_sub_bytes(q: &mut AesPlanes) {
    let [x7, x6, x5, x4, x3, x2, x1, x0] = *q;

    // Top linear layer.
    let y14 = x3 ^ x5;
    let y13 = x0 ^ x6;
    let y9 = x0 ^ x3;
    let y8 = x0 ^ x5;
    let t0 = x1 ^ x2;
    let y1 = t0 ^ x7;
    let y4 = y1 ^ x3;
    let y12 = y13 ^ y14;
    let y2 = y1 ^ x0;
    let y5 = y1 ^ x6;
    let y3 = y5 ^ y8;
    let t1 = x4 ^ y12;
    let y15 = t1 ^ x5;
    let y20 = t1 ^ x1;
    let y6 = y15 ^ x7;
    let y10 = y15 ^ t0;
    let y11 = y20 ^ y9;
    let y7 = x7 ^ y11;
    let y17 = y10 ^ y11;
    let y19 = y10 ^ y8;
    let y16 = t0 ^ y11;
    let y21 = y13 ^ y16;
    let y18 = x0 ^ y16;

    // Shared non-linear layer: inversion in GF(2^4)^2.
    let t2 = y12 & y15;
    let t3 = y3 & y6;
    let t4 = t3 ^ t2;
    let t5 = y4 & x7;
    let t6 = t5 ^ t2;
    let t7 = y13 & y16;
    let t8 = y5 & y1;
    let t9 = t8 ^ t7;
    let t10 = y2 & y7;
    let t11 = t10 ^ t7;
    let t12 = y9 & y11;
    let t13 = y14 & y17;
    let t14 = t13 ^ t12;
    let t15 = y8 & y10;
    let t16 = t15 ^ t12;
    let t17 = t4 ^ t14;
    let t18 = t6 ^ t16;
    let t19 = t9 ^ t14;
    let t20 = t11 ^ t16;
    let t21 = t17 ^ y20;
    let t22 = t18 ^ y19;
    let t23 = t19 ^ y21;
    let t24 = t20 ^ y18;
    let t25 = t21 ^ t22;
    let t26 = t21 & t23;
    let t27 = t24 ^ t26;
    let t28 = t25 & t27;
    let t29 = t28 ^ t22;
    let t30 = t23 ^ t24;
    let t31 = t22 ^ t26;
    let t32 = t31 & t30;
    let t33 = t32 ^ t24;
    let t34 = t23 ^ t33;
    let t35 = t27 ^ t33;
    let t36 = t24 & t35;
    let t37 = t36 ^ t34;
    let t38 = t27 ^ t36;
    let t39 = t29 & t38;
    let t40 = t25 ^ t39;
    let t41 = t40 ^ t37;
    let t42 = t29 ^ t33;
    let t43 = t29 ^ t40;
    let t44 = t33 ^ t37;
    let t45 = t42 ^ t41;
    let z0 = t44 & y15;
    let z1 = t37 & y6;
    let z2 = t33 & x7;
    let z3 = t43 & y16;
    let z4 = t40 & y1;
    let z5 = t29 & y7;
    let z6 = t42 & y11;
    let z7 = t45 & y17;
    let z8 = t41 & y10;
    let z9 = t44 & y12;
    let z10 = t37 & y3;
    let z11 = t33 & y4;
    let z12 = t43 & y13;
    let z13 = t40 & y5;
    let z14 = t29 & y2;
    let z15 = t42 & y9;
    let z16 = t45 & y14;
    let z17 = t41 & y8;

    // Bottom linear layer, including the affine constant 0x63.
    let t46 = z15 ^ z16;
    let t47 = z10 ^ z11;
    let t48 = z5 ^ z13;
    let t49 = z9 ^ z10;
    let t50 = z2 ^ z12;
    let t51 = z2 ^ z5;
    let t52 = z7 ^ z8;
    let t53 = z0 ^ z3;
    let t54 = z6 ^ z7;
    let t55 = z16 ^ z17;
    let t56 = z12 ^ t48;
    let t57 = t50 ^ t53;
    let t58 = z4 ^ t46;
    let t59 = z3 ^ t54;
    let t60 = t46 ^ t57;
    let t61 = z14 ^ t57;
    let t62 = t52 ^ t58;
    let t63 = t49 ^ t58;
    let t64 = z4 ^ t59;
    let t65 = t61 ^ t62;
    let t66 = z1 ^ t63;
    let s0 = t59 ^ t63;
    let s6 = t56 ^ !t62;
    let s7 = t48 ^ !t60;
    let t67 = t64 ^ t65;
    let s3 = t53 ^ t66;
    let s4 = t51 ^ t66;
    let s5 = t47 ^ t65;
    let s1 = t64 ^ !s3;
    let s2 = t55 ^ !t67;
    *q = [s7, s6, s5, s4, s3, s2, s1, s0];
}

/// Copies a 16-bit block mask into every block of a plane.
const fn aes_every_block(mask: u16) -> u128 {
    mask as u128 * 0x0001_0001_0001_0001_0001_0001_0001_0001
}

/// Row `r` rotates left by `r` columns, which moves its bits down by `4 * r` places.
fn aes_shift_rows(q: &mut AesPlanes) {
    for plane in q {
        let x = *plane;
        *plane = (x & aes_every_block(0x1111))
            | ((x >> 4) & aes_every_block(0x0222))
            | ((x << 12) & aes_every_block(0x2000))
            | ((x >> 8) & aes_every_block(0x0044))
            | ((x << 8) & aes_every_block(0x4400))
            | ((x >> 12) & aes_every_block(0x0008))
            | ((x << 4) & aes_every_block(0x8880));
    }
}

/// `out[r] = 2 * (a[r] ^ a[r+1]) ^ a[r+1] ^ a[r+2] ^ a[r+3]` for each column.
fn aes_mix_columns(q: &mut AesPlanes) {
    let next_row =
        |x: u128| ((x >> 1) & aes_every_block(0x7777)) | ((x << 3) & aes_every_block(0x8888));
    let next: AesPlanes = std::array::from_fn(|bit| next_row(q[bit]));
    let pair: AesPlanes = std::array::from_fn(|bit| q[bit] ^ next[bit]);
    // Doubling moves each bit up one plane and folds bit 7 back with the polynomial 0x1b.
    let top = pair[7];
    let doubled = [
        top,
        pair[0] ^ top,
        pair[1],
        pair[2] ^ top,
        pair[3] ^ top,
        pair[4],
        pair[5],
        pair[6],
    ];
    *q = std::array::from_fn(|bit| doubled[bit] ^ next[bit] ^ next_row(next_row(pair[bit])));
}

fn aes_add_round_key(q: &mut AesPlanes, round_key: &AesPlanes) {
    for (plane, key) in q.iter_mut().zip(round_key) {
        *plane ^= key;
    }
}

/// SubWord from the key schedule, through the same circuit as the cipher rounds.
fn aes_sub_word(word: [u8; 4]) -> [u8; 4] {
    let mut blocks = [0u8; AES_BATCH_BYTES];
    blocks[..4].copy_from_slice(&word);
    let mut planes = aes_bitslice(&blocks);
    aes_sub_bytes(&mut planes);
    let substituted = aes_unbitslice(&planes);
    std::array::from_fn(|i| substituted[i])
}

/// AES-GCM with a `KEY_LEN`-byte key: the key schedule and GHASH subkey, reusable across records.
#[derive(Clone)]
pub struct AesGcm<const KEY_LEN: usize> {
    round_keys: Vec<AesPlanes>,
    ghash_key: u128,
}

pub type Aes128Gcm = AesGcm<16>;
pub type Aes256Gcm = AesGcm<32>;

impl<const KEY_LEN: usize> AesGcm<KEY_LEN> {
    pub fn new(key: &[u8; KEY_LEN]) -> Self {
        const { assert!(KEY_LEN == 16 || KEY_LEN == 32, "AES-GCM keys hold 16 or 32 bytes") };
        let key_words = KEY_LEN / 4;
        let rounds = key_words + 6;
        let mut words: Vec<[u8; 4]> = key
            .chunks_exact(4)
            .map(|w| [w[0], w[1], w[2], w[3]])
            .collect();
        let mut round_constant = 1u8;
        for i in key_words..4 * (rounds + 1) {
            let mut word = words[i - 1];
            if i % key_words == 0 {
                word.rotate_left(1);
                word = aes_sub_word(word);
                word[0] ^= round_constant;
                round_constant =
                    (round_constant << 1) ^ (0x1b & (round_constant >> 7).wrapping_neg());
            } else if key_words == 8 && i % key_words == 4 {
                word = aes_sub_word(word);
            }
            let previous = words[i - key_words];
            words.push(std::array::from_fn(|b| previous[b] ^ word[b]));
        }
        let round_keys = words
            .chunks_exact(4)
            .map(|round_key| {
                let block = round_key.concat();
                aes_bitslice(&std::array::from_fn(|i| block[i % 16]))
            })
            .collect();
        let mut cipher = Self {
            round_keys,
            ghash_key: 0,
        };
        cipher.ghash_key = u128::from_be_bytes(cipher.encrypt_block(&[0u8; 16]));
        cipher
    }

    fn encrypt_batch(&self, blocks: &[u8; AES_BATCH_BYTES]) -> [u8; AES_BATCH_BYTES] {
        let mut state = aes_bitslice(blocks);
        let last = self.round_keys.len() - 1;
        aes_add_round_key(&mut state, &self.round_keys[0]);
        for round_key in &self.round_keys[1..last] {
            aes_sub_bytes(&mut state);
            aes_shift_rows(&mut state);
            aes_mix_columns(&mut state);
            aes_add_round_key(&mut state, round_key);
        }
        aes_sub_bytes(&mut state);
        aes_shift_rows(&mut state);
        aes_add_round_key(&mut state, &self.round_keys[last]);
        aes_unbitslice(&state)
    }

    pub fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut blocks = [0u8; AES_BATCH_BYTES];
        blocks[..16].copy_from_slice(block);
        let encrypted = self.encrypt_batch(&blocks);
        std::array::from_fn(|i| encrypted[i])
    }

    fn counter_block(nonce: &[u8; 12], counter: u32) -> [u8; 16] {
        let mut block = [0u8; 16];
        block[..12].copy_from_slice(nonce);
        block[12..].copy_from_slice(&counter.to_be_bytes());
        block
    }

    /// GCTR over `input`, starting at counter 2 (counter 1 masks the tag).
    fn gctr(&self, nonce: &[u8; 12], input: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(input.len() + 16);
        let mut counter = 2u32;
        for chunk in input.chunks(AES_BATCH_BYTES) {
            let mut counters = [0u8; AES_BATCH_BYTES];
            for block in counters.chunks_exact_mut(16) {
                block.copy_from_slice(&Self::counter_block(nonce, counter));
                counter = counter.wrapping_add(1);
            }
            let keystream = self.encrypt_batch(&counters);
            out.extend(chunk.iter().zip(keystream).map(|(b, k)| b ^ k));
        }
        out
    }

    /// Multiplication by the GHASH subkey in GF(2^128), one masked bit at a time.
    fn ghash_mul(&self, x: u128) -> u128 {
        const REDUCTION: u128 = 0xe1 << 120;
        let mut product = 0u128;
        let mut v = self.ghash_key;
        for i in (0..128).rev() {
            product ^= v & 0u128.wrapping_sub((x >> i) & 1);
            v = (v >> 1) ^ (REDUCTION & 0u128.wrapping_sub(v & 1));
        }
        product
    }

    fn tag(&self, nonce: &[u8; 12], aad: &[u8], ciphertext: &[u8]) -> [u8; 16] {
        let mut acc = 0u128;
        for chunk in aad.chunks(16).chain(ciphertext.chunks(16)) {
            let mut block = [0u8; 16];
            block[..chunk.len()].copy_from_slice(chunk);
            acc = self.ghash_mul(acc ^ u128::from_be_bytes(block));
        }
        let lengths = ((aad.len() as u128 * 8) << 64) | (ciphertext.len() as u128 * 8);
        acc = self.ghash_mul(acc ^ lengths);
        let mask = u128::from_be_bytes(self.encrypt_block(&Self::counter_block(nonce, 1)));
        (acc ^ mask).to_be_bytes()
    }

    pub fn seal(&self, nonce: &[u8; 12], aad: &[u8], plaintext: &[u8]) -> Vec<u8> {
        let mut out = self.gctr(nonce, plaintext);
        let tag = self.tag(nonce, aad, &out);
        out.extend_from_slice(&tag);
        out
    }

    pub fn open(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        ciphertext_and_tag: &[u8],
    ) -> Result<Vec<u8>, String> {
        let bits = KEY_LEN * 8;
        let split = ciphertext_and_tag
            .len()
            .checked_sub(16)
            .ok_or_else(|| format!("AES-{bits}-GCM ciphertext shorter than 16-byte tag"))?;
        let (ciphertext, tag) = ciphertext_and_tag.split_at(split);
        if !ct_eq(&self.tag(nonce, aad, ciphertext), tag) {
            return Err(format!("AES-{bits}-GCM authentication tag mismatch"));
        }
        Ok(self.gctr(nonce, ciphertext))
    }

    /// Reads a hex key and nonce for the text-based API.
    fn from_hex(key_hex: &str, nonce_hex: &str) -> Result<(Self, [u8; 12]), String> {
        let key = <[u8; KEY_LEN]>::try_from(hex_decode(key_hex)?);
        let nonce = <[u8; 12]>::try_from(hex_decode(nonce_hex)?);
        match (key, nonce) {
            (Ok(key), Ok(nonce)) => Ok((Self::new(&key), nonce)),
            _ => Err(format!(
                "AES-{}-GCM requires {KEY_LEN}-byte key and 12-byte nonce",
                KEY_LEN * 8
            )),
        }
    }

    fn seal_b64(
        key_hex: &str,
        nonce_hex: &str,
        aad: &str,
        plaintext: &str,
    ) -> Result<String, String> {
        let (cipher, nonce) = Self::from_hex(key_hex, nonce_hex)?;
        let sealed = cipher.seal(&nonce, aad.as_bytes(), plaintext.as_bytes());
        Ok(base64_encode(&sealed))
    }

    fn open_b64(
        key_hex: &str,
        nonce_hex: &str,
        aad: &str,
        ciphertext_b64: &str,
    ) -> Result<String, String> {
        let (cipher, nonce) = Self::from_hex(key_hex, nonce_hex)?;
        let plaintext = cipher.open(&nonce, aad.as_bytes(), &base64_decode(ciphertext_b64)?)?;
        String::from_utf8(plaintext)
            .map_err(|e| format!("decrypted plaintext is not valid UTF-8: {e}"))
    }
}

pub fn aes128_gcm_seal(key: &[u8; 16], nonce: &[u8; 12], aad: &[u8], plaintext: &[u8]) -> Vec<u8> {
    Aes128Gcm::new(key).seal(nonce, aad, plaintext)
}

pub fn aes128_gcm_open(
    key: &[u8; 16],
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext_and_tag: &[u8],
) -> Result<Vec<u8>, String> {
    Aes128Gcm::new(key).open(nonce, aad, ciphertext_and_tag)
}

pub fn aes256_gcm_seal(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], plaintext: &[u8]) -> Vec<u8> {
    Aes256Gcm::new(key).seal(nonce, aad, plaintext)
}

pub fn aes256_gcm_open(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext_and_tag: &[u8],
) -> Result<Vec<u8>, String> {
    Aes256Gcm::new(key).open(nonce, aad, ciphertext_and_tag)
}

pub fn aes128_gcm_seal_b64(
    key_hex: &str,
    nonce_hex: &str,
    aad: &str,
    plaintext: &str,
) -> Result<String, String> {
    Aes128Gcm::seal_b64(key_hex, nonce_hex, aad, plaintext)
}

pub fn aes128_gcm_open_b64(
    key_hex: &str,
    nonce_hex: &str,
    aad: &str,
    ciphertext_b64: &str,
) -> Result<String, String> {
    Aes128Gcm::open_b64(key_hex, nonce_hex, aad, ciphertext_b64)
}

/// Seals UTF-8 text with a 64-digit hex key and a 24-digit hex nonce.
pub fn aes256_gcm_seal_b64(
    key_hex: &str,
    nonce_hex: &str,
    aad: &str,
    plaintext: &str,
) -> Result<String, String> {
    Aes256Gcm::seal_b64(key_hex, nonce_hex, aad, plaintext)
}

/// Opens the output of [`aes256_gcm_seal_b64`].
pub fn aes256_gcm_open_b64(
    key_hex: &str,
    nonce_hex: &str,
    aad: &str,
    ciphertext_b64: &str,
) -> Result<String, String> {
    Aes256Gcm::open_b64(key_hex, nonce_hex, aad, ciphertext_b64)
}

// ============================================================================
// SHA-384 + HMAC-SHA384 (FIPS 180-4, RFC 2104)
// ============================================================================

pub fn sha384_bytes(input: &[u8]) -> [u8; 48] {
    const SHA384_IV: [u64; 8] = [
        0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
        0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4,
    ];
    let wide = sha512_core(SHA384_IV, input);
    let mut out = [0u8; 48];
    out.copy_from_slice(&wide[..48]);
    out
}

pub fn hmac_sha384_bytes(key: &[u8], msg: &[u8]) -> [u8; 48] {
    let mut block = [0u8; 128];
    if key.len() > 128 {
        block[..48].copy_from_slice(&sha384_bytes(key));
    } else {
        block[..key.len()].copy_from_slice(key);
    }
    let inner: Vec<u8> = block.iter().map(|b| b ^ 0x36).chain(msg.iter().copied()).collect();
    let inner_hash = sha384_bytes(&inner);
    let outer: Vec<u8> = block.iter().map(|b| b ^ 0x5c).chain(inner_hash).collect();
    sha384_bytes(&outer)
}

/// Hash functions accepted in certificate and handshake signatures. SHA-1 and MD5 are excluded.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HashAlg {
    Sha256,
    Sha384,
    Sha512,
}

impl HashAlg {
    pub fn digest(self, msg: &[u8]) -> Vec<u8> {
        match self {
            HashAlg::Sha256 => sha256_bytes(msg).to_vec(),
            HashAlg::Sha384 => sha384_bytes(msg).to_vec(),
            HashAlg::Sha512 => sha512_bytes(msg).to_vec(),
        }
    }

    pub fn output_len(self) -> usize {
        match self {
            HashAlg::Sha256 => 32,
            HashAlg::Sha384 => 48,
            HashAlg::Sha512 => 64,
        }
    }

    fn name(self) -> &'static str {
        match self {
            HashAlg::Sha256 => "SHA256",
            HashAlg::Sha384 => "SHA384",
            HashAlg::Sha512 => "SHA512",
        }
    }

    fn from_oid(oid: &str) -> Option<Self> {
        match oid {
            "2.16.840.1.101.3.4.2.1" => Some(HashAlg::Sha256),
            "2.16.840.1.101.3.4.2.2" => Some(HashAlg::Sha384),
            "2.16.840.1.101.3.4.2.3" => Some(HashAlg::Sha512),
            _ => None,
        }
    }

    /// The final arc of this hash's OID under 2.16.840.1.101.3.4.2.
    fn oid_arc(self) -> u8 {
        match self {
            HashAlg::Sha256 => 1,
            HashAlg::Sha384 => 2,
            HashAlg::Sha512 => 3,
        }
    }
}

// ============================================================================
// Montgomery Arithmetic over little-endian 64-bit limbs (shared by RSA and ECDSA)
// ============================================================================

/// `-m^-1 mod 2^64` for odd `m`.
fn mont_n0(m0: u64) -> u64 {
    let mut inv = 1u64;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
    }
    inv.wrapping_neg()
}

/// `a -= b`, returning the borrow.
fn limbs_sub(a: &mut [u64], b: &[u64]) -> u64 {
    let mut borrow = 0u64;
    for (x, &y) in a.iter_mut().zip(b) {
        let (d1, b1) = x.overflowing_sub(y);
        let (d2, b2) = d1.overflowing_sub(borrow);
        *x = d2;
        borrow = (b1 | b2) as u64;
    }
    borrow
}

/// `a += b & mask`, returning the carry.
fn limbs_add_masked(a: &mut [u64], b: &[u64], mask: u64) -> u64 {
    let mut carry = 0u64;
    for (x, &y) in a.iter_mut().zip(b) {
        let sum = *x as u128 + (y & mask) as u128 + carry as u128;
        *x = sum as u64;
        carry = (sum >> 64) as u64;
    }
    carry
}

/// Reduces `carry:a < 2m` to `a mod m` without secret-dependent branches.
fn limbs_reduce_once(a: &mut [u64], carry: u64, m: &[u64]) {
    let borrow = limbs_sub(a, m);
    let was_below_modulus = (borrow & (carry ^ 1)).wrapping_neg();
    limbs_add_masked(a, m, was_below_modulus);
}

fn limbs_double_mod(a: &mut [u64], m: &[u64]) {
    let mut carry = 0u64;
    for x in a.iter_mut() {
        let next = *x >> 63;
        *x = (*x << 1) | carry;
        carry = next;
    }
    limbs_reduce_once(a, carry, m);
}

/// CIOS Montgomery product `a * b * R^-1 mod m`. The result is left in `t[..m.len()]`,
/// where `t` is scratch space with `m.len() + 2` limbs.
fn mont_mul_into(t: &mut [u64], a: &[u64], b: &[u64], m: &[u64], n0: u64) {
    let k = m.len();
    t.fill(0);
    for &bi in b {
        let mut carry = 0u128;
        for j in 0..k {
            let cur = t[j] as u128 + a[j] as u128 * bi as u128 + carry;
            t[j] = cur as u64;
            carry = cur >> 64;
        }
        let cur = t[k] as u128 + carry;
        t[k] = cur as u64;
        t[k + 1] = (cur >> 64) as u64;

        let q = t[0].wrapping_mul(n0);
        carry = (t[0] as u128 + q as u128 * m[0] as u128) >> 64;
        for j in 1..k {
            let cur = t[j] as u128 + q as u128 * m[j] as u128 + carry;
            t[j - 1] = cur as u64;
            carry = cur >> 64;
        }
        let cur = t[k] as u128 + carry;
        t[k - 1] = cur as u64;
        t[k] = t[k + 1] + (cur >> 64) as u64;
    }
    let carry = t[k];
    limbs_reduce_once(&mut t[..k], carry, m);
}

// ============================================================================
// Arbitrary-Precision Unsigned Integer + RSA Verification (RFC 8017)
// ============================================================================

/// Arbitrary-precision unsigned integer: little-endian limbs without high zero limbs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BigUint {
    limbs: Vec<u64>,
}

impl PartialOrd for BigUint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BigUint {
    fn cmp(&self, other: &Self) -> Ordering {
        self.limbs
            .len()
            .cmp(&other.limbs.len())
            .then_with(|| self.limbs.iter().rev().cmp(other.limbs.iter().rev()))
    }
}

impl BigUint {
    fn from_limbs(mut limbs: Vec<u64>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Self { limbs }
    }

    pub fn from_be_bytes(bytes: &[u8]) -> Self {
        let limbs = bytes
            .rchunks(8)
            .map(|chunk| chunk.iter().fold(0u64, |acc, &b| (acc << 8) | b as u64))
            .collect();
        Self::from_limbs(limbs)
    }

    /// Big-endian bytes left-padded to `len`, or `None` when the value does not fit.
    pub fn to_be_bytes(&self, len: usize) -> Option<Vec<u8>> {
        if self.bit_len() > len * 8 {
            return None;
        }
        let mut out = vec![0u8; len];
        for (i, byte) in out.iter_mut().rev().enumerate() {
            let limb = self.limbs.get(i / 8).copied().unwrap_or(0);
            *byte = (limb >> (8 * (i % 8))) as u8;
        }
        Some(out)
    }

    pub fn bit_len(&self) -> usize {
        self.limbs.last().map_or(0, |top| {
            self.limbs.len() * 64 - top.leading_zeros() as usize
        })
    }

    pub fn is_odd(&self) -> bool {
        self.limbs.first().is_some_and(|l| l & 1 == 1)
    }

    /// `self^exponent mod modulus`. Requires an odd modulus above 1 and `self < modulus`.
    /// Runs in time dependent on the exponent, so use it with public exponents only.
    pub fn modexp(&self, exponent: &BigUint, modulus: &BigUint) -> Option<BigUint> {
        if !modulus.is_odd() || modulus.bit_len() < 2 || self >= modulus {
            return None;
        }
        let m = &modulus.limbs;
        let k = m.len();
        let n0 = mont_n0(m[0]);

        let mut one = vec![0u64; k];
        one[0] = 1;
        let mut r_mod_m = one.clone();
        for _ in 0..64 * k {
            limbs_double_mod(&mut r_mod_m, m);
        }
        let mut r2_mod_m = r_mod_m.clone();
        for _ in 0..64 * k {
            limbs_double_mod(&mut r2_mod_m, m);
        }

        let mut scratch = vec![0u64; k + 2];
        let mut base = self.limbs.clone();
        base.resize(k, 0);
        mont_mul_into(&mut scratch, &base, &r2_mod_m, m, n0);
        base.copy_from_slice(&scratch[..k]);

        let mut acc = r_mod_m;
        for i in (0..exponent.bit_len()).rev() {
            mont_mul_into(&mut scratch, &acc, &acc, m, n0);
            acc.copy_from_slice(&scratch[..k]);
            if (exponent.limbs[i / 64] >> (i % 64)) & 1 == 1 {
                mont_mul_into(&mut scratch, &acc, &base, m, n0);
                acc.copy_from_slice(&scratch[..k]);
            }
        }
        mont_mul_into(&mut scratch, &acc, &one, m, n0);
        scratch.truncate(k);
        Some(Self::from_limbs(scratch))
    }
}

const RSA_MIN_MODULUS_BITS: usize = 2048;
const RSA_MAX_MODULUS_BITS: usize = 8192;

/// RSAVP1: recovers the encoded message (`k` bytes) from a signature.
fn rsa_recover_encoded(n: &BigUint, e: &BigUint, signature: &[u8]) -> Option<Vec<u8>> {
    let modulus_bits = n.bit_len();
    let exponent_ok = e.is_odd() && e.bit_len() >= 2 && e.bit_len() <= 64;
    if !(RSA_MIN_MODULUS_BITS..=RSA_MAX_MODULUS_BITS).contains(&modulus_bits) || !exponent_ok {
        return None;
    }
    let k = modulus_bits.div_ceil(8);
    if signature.len() != k {
        return None;
    }
    BigUint::from_be_bytes(signature).modexp(e, n)?.to_be_bytes(k)
}

/// RFC 8017 §8.2.2 RSASSA-PKCS1-v1_5 verification. Compares the whole encoded message.
pub fn rsa_pkcs1v15_verify(
    n: &BigUint,
    e: &BigUint,
    hash: HashAlg,
    msg: &[u8],
    signature: &[u8],
) -> bool {
    let Some(encoded) = rsa_recover_encoded(n, e, signature) else {
        return false;
    };
    let hash_len = hash.output_len() as u8;
    // DigestInfo ::= SEQUENCE { SEQUENCE { OID hash, NULL }, OCTET STRING digest }
    let mut digest_info = vec![0x30, 0x11 + hash_len, 0x30, 0x0d, 0x06, 0x09];
    digest_info.extend_from_slice(&[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02]);
    digest_info.extend_from_slice(&[hash.oid_arc(), 0x05, 0x00, 0x04, hash_len]);
    digest_info.extend_from_slice(&hash.digest(msg));

    let mut expected = vec![0x00, 0x01];
    expected.resize(encoded.len() - digest_info.len() - 1, 0xff);
    expected.push(0x00);
    expected.extend_from_slice(&digest_info);
    ct_eq(&expected, &encoded)
}

fn mgf1(hash: HashAlg, seed: &[u8], len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len + hash.output_len());
    let mut counter = 0u32;
    while out.len() < len {
        let mut block = seed.to_vec();
        block.extend_from_slice(&counter.to_be_bytes());
        out.extend_from_slice(&hash.digest(&block));
        counter += 1;
    }
    out.truncate(len);
    out
}

/// RFC 8017 §8.1.2 RSASSA-PSS verification with MGF1 over the same hash and `saltLen = hashLen`.
pub fn rsa_pss_verify(
    n: &BigUint,
    e: &BigUint,
    hash: HashAlg,
    msg: &[u8],
    signature: &[u8],
) -> bool {
    let Some(recovered) = rsa_recover_encoded(n, e, signature) else {
        return false;
    };
    let em_bits = n.bit_len() - 1;
    let em_len = em_bits.div_ceil(8);
    let (overflow, encoded) = recovered.split_at(recovered.len() - em_len);
    let hash_len = hash.output_len();
    let db_len = em_len - hash_len - 1;
    let (masked_db, tail) = encoded.split_at(db_len);
    let (h, trailer) = tail.split_at(hash_len);
    let unused_bits_mask = 0xffu8 >> (8 * em_len - em_bits);
    if overflow.iter().any(|&b| b != 0)
        || trailer != [0xbc]
        || masked_db[0] & !unused_bits_mask != 0
    {
        return false;
    }
    let mut db: Vec<u8> = masked_db
        .iter()
        .zip(mgf1(hash, h, db_len))
        .map(|(m, d)| m ^ d)
        .collect();
    db[0] &= unused_bits_mask;
    let (padding, salt) = db.split_at(db_len - hash_len);
    let (separator, zeros) = match padding.split_last() {
        Some(parts) => parts,
        None => return false,
    };
    if *separator != 0x01 || zeros.iter().any(|&b| b != 0) {
        return false;
    }
    let mut m_prime = vec![0u8; 8];
    m_prime.extend_from_slice(&hash.digest(msg));
    m_prime.extend_from_slice(salt);
    ct_eq(&hash.digest(&m_prime), h)
}

// ============================================================================
// NIST Prime Curves: P-256 (sign, verify, ECDH) and P-384 (verify)
// ============================================================================

type Limbs<const N: usize> = [u64; N];

fn limbs_from_hex<const N: usize>(hex: &str) -> Limbs<N> {
    limbs_from_be_bytes(&hex_decode(hex).unwrap_or_default())
}

/// Reads up to `8 * N` big-endian bytes.
fn limbs_from_be_bytes<const N: usize>(bytes: &[u8]) -> Limbs<N> {
    let mut out = [0u64; N];
    for (limb, chunk) in out.iter_mut().zip(bytes.rchunks(8)) {
        *limb = chunk.iter().fold(0u64, |acc, &b| (acc << 8) | b as u64);
    }
    out
}

fn limbs_to_be_bytes<const N: usize>(limbs: &Limbs<N>) -> Vec<u8> {
    limbs.iter().rev().flat_map(|l| l.to_be_bytes()).collect()
}

fn limbs_less_than<const N: usize>(a: &Limbs<N>, b: &Limbs<N>) -> bool {
    let mut difference = *a;
    limbs_sub(&mut difference, b) == 1
}

/// All-ones when `a` is zero, otherwise zero.
fn limbs_zero_mask<const N: usize>(a: &Limbs<N>) -> u64 {
    let merged = a.iter().fold(0u64, |acc, l| acc | l);
    ((merged | merged.wrapping_neg()) >> 63).wrapping_sub(1)
}

fn limbs_select<const N: usize>(mask: u64, on: &Limbs<N>, off: &Limbs<N>) -> Limbs<N> {
    std::array::from_fn(|i| (on[i] & mask) | (off[i] & !mask))
}

/// A fixed-size odd modulus with its Montgomery constants.
struct Modulus<const N: usize> {
    m: Limbs<N>,
    n0: u64,
    one: Limbs<N>,
    r2: Limbs<N>,
}

impl<const N: usize> Modulus<N> {
    fn new(m: Limbs<N>) -> Self {
        let mut one = [0u64; N];
        one[0] = 1;
        for _ in 0..64 * N {
            limbs_double_mod(&mut one, &m);
        }
        let mut r2 = one;
        for _ in 0..64 * N {
            limbs_double_mod(&mut r2, &m);
        }
        Self {
            m,
            n0: mont_n0(m[0]),
            one,
            r2,
        }
    }

    fn mul(&self, a: &Limbs<N>, b: &Limbs<N>) -> Limbs<N> {
        let mut scratch = [0u64; 8];
        mont_mul_into(&mut scratch[..N + 2], a, b, &self.m, self.n0);
        std::array::from_fn(|i| scratch[i])
    }

    fn sq(&self, a: &Limbs<N>) -> Limbs<N> {
        self.mul(a, a)
    }

    fn add(&self, a: &Limbs<N>, b: &Limbs<N>) -> Limbs<N> {
        let mut out = *a;
        let carry = limbs_add_masked(&mut out, b, u64::MAX);
        limbs_reduce_once(&mut out, carry, &self.m);
        out
    }

    fn sub(&self, a: &Limbs<N>, b: &Limbs<N>) -> Limbs<N> {
        let mut out = *a;
        let borrow = limbs_sub(&mut out, b);
        limbs_add_masked(&mut out, &self.m, borrow.wrapping_neg());
        out
    }

    fn to_mont(&self, a: &Limbs<N>) -> Limbs<N> {
        self.mul(a, &self.r2)
    }

    fn from_mont(&self, a: &Limbs<N>) -> Limbs<N> {
        let mut unit = [0u64; N];
        unit[0] = 1;
        self.mul(a, &unit)
    }

    fn reduce_once(&self, a: &Limbs<N>) -> Limbs<N> {
        let mut out = *a;
        limbs_reduce_once(&mut out, 0, &self.m);
        out
    }

    /// Inverse by Fermat's little theorem. The exponent `m - 2` is public.
    fn inv(&self, a: &Limbs<N>) -> Limbs<N> {
        let mut exponent = self.m;
        let mut two = [0u64; N];
        two[0] = 2;
        limbs_sub(&mut exponent, &two);
        let mut acc = self.one;
        for i in (0..64 * N).rev() {
            acc = self.sq(&acc);
            if (exponent[i / 64] >> (i % 64)) & 1 == 1 {
                acc = self.mul(&acc, a);
            }
        }
        acc
    }
}

/// A point in Jacobian coordinates (`x = X/Z^2`, `y = Y/Z^3`) in Montgomery form.
/// The point at infinity has `Z = 0`.
#[derive(Clone, Copy)]
struct JacobianPoint<const N: usize> {
    x: Limbs<N>,
    y: Limbs<N>,
    z: Limbs<N>,
}

/// A short Weierstrass curve `y^2 = x^3 - 3x + b` with prime order `n`.
struct Curve<const N: usize> {
    field: Modulus<N>,
    scalar: Modulus<N>,
    b: Limbs<N>,
    base: JacobianPoint<N>,
}

fn p256() -> &'static Curve<4> {
    static CURVE: OnceLock<Curve<4>> = OnceLock::new();
    CURVE.get_or_init(|| {
        Curve::new(
            "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff",
            "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
            "5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b",
            "6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
            "4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
        )
    })
}

fn p384() -> &'static Curve<6> {
    static CURVE: OnceLock<Curve<6>> = OnceLock::new();
    CURVE.get_or_init(|| {
        Curve::new(
            "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
            "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
            "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef",
            "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7",
            "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f",
        )
    })
}

impl<const N: usize> Curve<N> {
    fn new(p: &str, n: &str, b: &str, gx: &str, gy: &str) -> Self {
        let field = Modulus::new(limbs_from_hex(p));
        let base = JacobianPoint {
            x: field.to_mont(&limbs_from_hex(gx)),
            y: field.to_mont(&limbs_from_hex(gy)),
            z: field.one,
        };
        Self {
            b: field.to_mont(&limbs_from_hex(b)),
            scalar: Modulus::new(limbs_from_hex(n)),
            field,
            base,
        }
    }

    fn infinity(&self) -> JacobianPoint<N> {
        JacobianPoint {
            x: self.field.one,
            y: self.field.one,
            z: [0u64; N],
        }
    }

    fn double(&self, p: &JacobianPoint<N>) -> JacobianPoint<N> {
        let f = &self.field;
        let delta = f.sq(&p.z);
        let gamma = f.sq(&p.y);
        let beta = f.mul(&p.x, &gamma);
        let slope = f.mul(&f.sub(&p.x, &delta), &f.add(&p.x, &delta));
        let alpha = f.add(&f.add(&slope, &slope), &slope);
        let beta2 = f.add(&beta, &beta);
        let beta4 = f.add(&beta2, &beta2);
        let x = f.sub(&f.sq(&alpha), &f.add(&beta4, &beta4));
        let z = f.sub(&f.sub(&f.sq(&f.add(&p.y, &p.z)), &gamma), &delta);
        let gamma2 = f.add(&gamma, &gamma);
        let gamma_sq4 = f.sq(&gamma2);
        let y = f.sub(
            &f.mul(&alpha, &f.sub(&beta4, &x)),
            &f.add(&gamma_sq4, &gamma_sq4),
        );
        JacobianPoint { x, y, z }
    }

    /// General addition. Infinity inputs are handled with masks. The `p == q` branch is
    /// unreachable from `scalar_mul`, whose scalars are below the group order.
    fn add(&self, p: &JacobianPoint<N>, q: &JacobianPoint<N>) -> JacobianPoint<N> {
        let f = &self.field;
        let z1z1 = f.sq(&p.z);
        let z2z2 = f.sq(&q.z);
        let u1 = f.mul(&p.x, &z2z2);
        let u2 = f.mul(&q.x, &z1z1);
        let s1 = f.mul(&f.mul(&p.y, &q.z), &z2z2);
        let s2 = f.mul(&f.mul(&q.y, &p.z), &z1z1);
        let h = f.sub(&u2, &u1);
        let r = f.sub(&s2, &s1);
        let p_infinite = limbs_zero_mask(&p.z);
        let q_infinite = limbs_zero_mask(&q.z);
        if limbs_zero_mask(&h) & limbs_zero_mask(&r) & !p_infinite & !q_infinite != 0 {
            return self.double(p);
        }
        let hh = f.sq(&h);
        let hhh = f.mul(&h, &hh);
        let v = f.mul(&u1, &hh);
        let x = f.sub(&f.sub(&f.sq(&r), &hhh), &f.add(&v, &v));
        let y = f.sub(&f.mul(&r, &f.sub(&v, &x)), &f.mul(&s1, &hhh));
        let z = f.mul(&f.mul(&p.z, &q.z), &h);
        let sum = JacobianPoint { x, y, z };
        Self::select(p_infinite, q, &Self::select(q_infinite, p, &sum))
    }

    fn select(mask: u64, on: &JacobianPoint<N>, off: &JacobianPoint<N>) -> JacobianPoint<N> {
        JacobianPoint {
            x: limbs_select(mask, &on.x, &off.x),
            y: limbs_select(mask, &on.y, &off.y),
            z: limbs_select(mask, &on.z, &off.z),
        }
    }

    /// Double-and-add-always multiplication for secret scalars below the group order.
    fn scalar_mul(&self, scalar: &Limbs<N>, point: &JacobianPoint<N>) -> JacobianPoint<N> {
        let mut acc = self.infinity();
        for i in (0..64 * N).rev() {
            acc = self.double(&acc);
            let sum = self.add(&acc, point);
            let bit_mask = ((scalar[i / 64] >> (i % 64)) & 1).wrapping_neg();
            acc = Self::select(bit_mask, &sum, &acc);
        }
        acc
    }

    /// `u1 * G + u2 * Q` for public inputs (Shamir's trick).
    fn double_scalar_mul(
        &self,
        u1: &Limbs<N>,
        u2: &Limbs<N>,
        q: &JacobianPoint<N>,
    ) -> JacobianPoint<N> {
        let both = self.add(&self.base, q);
        let mut acc = self.infinity();
        for i in (0..64 * N).rev() {
            acc = self.double(&acc);
            let bit = |s: &Limbs<N>| (s[i / 64] >> (i % 64)) & 1 == 1;
            match (bit(u1), bit(u2)) {
                (true, true) => acc = self.add(&acc, &both),
                (true, false) => acc = self.add(&acc, &self.base),
                (false, true) => acc = self.add(&acc, q),
                (false, false) => {}
            }
        }
        acc
    }

    /// Affine coordinates outside Montgomery form, or `None` for infinity.
    fn to_affine(&self, p: &JacobianPoint<N>) -> Option<(Limbs<N>, Limbs<N>)> {
        if limbs_zero_mask(&p.z) != 0 {
            return None;
        }
        let f = &self.field;
        let z_inv = f.inv(&p.z);
        let z_inv2 = f.sq(&z_inv);
        let x = f.mul(&p.x, &z_inv2);
        let y = f.mul(&f.mul(&p.y, &z_inv2), &z_inv);
        Some((f.from_mont(&x), f.from_mont(&y)))
    }

    /// Parses an uncompressed SEC 1 point and checks the curve equation.
    fn parse_public_key(&self, sec1: &[u8]) -> Option<JacobianPoint<N>> {
        if sec1.len() != 1 + 16 * N || sec1[0] != 0x04 {
            return None;
        }
        let f = &self.field;
        let (x_bytes, y_bytes) = sec1[1..].split_at(8 * N);
        let x: Limbs<N> = limbs_from_be_bytes(x_bytes);
        let y: Limbs<N> = limbs_from_be_bytes(y_bytes);
        if !limbs_less_than(&x, &f.m) || !limbs_less_than(&y, &f.m) {
            return None;
        }
        let (x, y) = (f.to_mont(&x), f.to_mont(&y));
        let x3 = f.mul(&f.sq(&x), &x);
        let three_x = f.add(&f.add(&x, &x), &x);
        let rhs = f.add(&f.sub(&x3, &three_x), &self.b);
        (f.sq(&y) == rhs).then_some(JacobianPoint { x, y, z: f.one })
    }

    /// Accepts scalars in `[1, n - 1]`.
    fn parse_scalar(&self, bytes: &[u8]) -> Option<Limbs<N>> {
        if bytes.len() > 8 * N {
            return None;
        }
        let k = limbs_from_be_bytes(bytes);
        (limbs_zero_mask(&k) == 0 && limbs_less_than(&k, &self.scalar.m)).then_some(k)
    }

    /// The leftmost bits of a digest, reduced modulo the group order.
    fn digest_scalar(&self, digest: &[u8]) -> Limbs<N> {
        let truncated = &digest[..digest.len().min(8 * N)];
        self.scalar.reduce_once(&limbs_from_be_bytes(truncated))
    }

    fn ecdsa_verify(&self, public_key: &[u8], digest: &[u8], signature_der: &[u8]) -> bool {
        self.ecdsa_verify_parsed(public_key, digest, signature_der)
            .unwrap_or(false)
    }

    fn ecdsa_verify_parsed(&self, public: &[u8], digest: &[u8], sig_der: &[u8]) -> Option<bool> {
        let q = self.parse_public_key(public)?;
        let (r_bytes, s_bytes) = parse_ecdsa_signature(sig_der).ok()?;
        let r = self.parse_scalar(r_bytes)?;
        let s = self.parse_scalar(s_bytes)?;
        let order = &self.scalar;
        // Multiplying one Montgomery-form factor by a plain factor yields a plain product.
        let w = order.inv(&order.to_mont(&s));
        let u1 = order.mul(&self.digest_scalar(digest), &w);
        let u2 = order.mul(&r, &w);
        let (x, _) = self.to_affine(&self.double_scalar_mul(&u1, &u2, &q))?;
        Some(order.reduce_once(&x) == r)
    }
}

fn parse_ecdsa_signature(der: &[u8]) -> Result<(&[u8], &[u8]), String> {
    let mut outer = Der::new(der);
    let mut seq = Der::new(outer.expect(TAG_SEQUENCE, "ECDSA signature")?.body);
    outer.finish("ECDSA signature")?;
    let r = parse_unsigned_integer(&mut seq, "ECDSA r")?;
    let s = parse_unsigned_integer(&mut seq, "ECDSA s")?;
    seq.finish("ECDSA signature values")?;
    Ok((r, s))
}

fn p256_secret_scalar(secret: &[u8; 32]) -> Result<Limbs<4>, String> {
    p256()
        .parse_scalar(secret)
        .ok_or_else(|| "P-256 secret key must be in the range [1, n - 1]".to_string())
}

fn p256_encode_point(point: &JacobianPoint<4>) -> Option<[u8; 65]> {
    let (x, y) = p256().to_affine(point)?;
    let mut out = [0u8; 65];
    out[0] = 0x04;
    out[1..33].copy_from_slice(&limbs_to_be_bytes(&x));
    out[33..].copy_from_slice(&limbs_to_be_bytes(&y));
    Some(out)
}

/// The uncompressed SEC 1 public key (`0x04 || X || Y`) for a P-256 secret.
pub fn p256_public_key(secret: &[u8; 32]) -> Result<[u8; 65], String> {
    let curve = p256();
    let scalar = p256_secret_scalar(secret)?;
    p256_encode_point(&curve.scalar_mul(&scalar, &curve.base))
        .ok_or_else(|| "P-256 public key is the point at infinity".to_string())
}

/// SEC 1 ECDH: the X coordinate of `secret * peer`.
pub fn p256_ecdh(secret: &[u8; 32], peer_public: &[u8]) -> Result<[u8; 32], String> {
    let curve = p256();
    let scalar = p256_secret_scalar(secret)?;
    let peer = curve
        .parse_public_key(peer_public)
        .ok_or_else(|| "invalid P-256 public key".to_string())?;
    let shared = p256_encode_point(&curve.scalar_mul(&scalar, &peer))
        .ok_or_else(|| "P-256 shared secret is the point at infinity".to_string())?;
    let mut out = [0u8; 32];
    out.copy_from_slice(&shared[1..33]);
    Ok(out)
}

/// Deterministic ECDSA-P256-SHA256 (RFC 6979) returning an ASN.1 DER `(r, s)` signature.
pub fn p256_ecdsa_sign(secret: &[u8; 32], msg: &[u8]) -> Result<Vec<u8>, String> {
    let curve = p256();
    let order = &curve.scalar;
    let d = p256_secret_scalar(secret)?;
    let z = curve.digest_scalar(&sha256_bytes(msg));

    // RFC 6979 §3.2 HMAC-SHA256 nonce generation.
    let mut key = [0u8; 32];
    let mut v = [1u8; 32];
    for separator in [0u8, 1] {
        let mut seed = v.to_vec();
        seed.push(separator);
        seed.extend_from_slice(secret);
        seed.extend_from_slice(&limbs_to_be_bytes(&z));
        key = hmac_sha256_bytes(&key, &seed);
        v = hmac_sha256_bytes(&key, &v);
    }
    loop {
        v = hmac_sha256_bytes(&key, &v);
        if let Some(k) = curve.parse_scalar(&v)
            && let Some((x, _)) = curve.to_affine(&curve.scalar_mul(&k, &curve.base))
        {
            let r = order.reduce_once(&x);
            let rd = order.mul(&order.to_mont(&r), &d);
            let s = order.mul(&order.inv(&order.to_mont(&k)), &order.add(&z, &rd));
            if limbs_zero_mask(&r) | limbs_zero_mask(&s) == 0 {
                let mut body = der_unsigned_integer(&limbs_to_be_bytes(&r));
                body.extend_from_slice(&der_unsigned_integer(&limbs_to_be_bytes(&s)));
                return Ok(der_tlv(TAG_SEQUENCE, &body));
            }
        }
        let mut retry = v.to_vec();
        retry.push(0);
        key = hmac_sha256_bytes(&key, &retry);
        v = hmac_sha256_bytes(&key, &v);
    }
}

/// Verifies an ASN.1 DER ECDSA-P256-SHA256 signature against an uncompressed SEC 1 public key.
pub fn p256_ecdsa_verify(public_key: &[u8], msg: &[u8], signature_der: &[u8]) -> bool {
    p256().ecdsa_verify(public_key, &sha256_bytes(msg), signature_der)
}

/// Verifies an ASN.1 DER ECDSA-P384 signature against an uncompressed SEC 1 public key.
pub fn p384_ecdsa_verify(
    public_key: &[u8],
    hash: HashAlg,
    msg: &[u8],
    signature_der: &[u8],
) -> bool {
    p384().ecdsa_verify(public_key, &hash.digest(msg), signature_der)
}

// ============================================================================
// ASN.1 DER Reader / Writer
// ============================================================================

const TAG_BOOLEAN: u8 = 0x01;
const TAG_INTEGER: u8 = 0x02;
const TAG_BIT_STRING: u8 = 0x03;
const TAG_OCTET_STRING: u8 = 0x04;
const TAG_NULL: u8 = 0x05;
const TAG_OID: u8 = 0x06;
const TAG_ENUMERATED: u8 = 0x0a;
const TAG_UTF8_STRING: u8 = 0x0c;
const TAG_NUMERIC_STRING: u8 = 0x12;
const TAG_PRINTABLE_STRING: u8 = 0x13;
const TAG_TELETEX_STRING: u8 = 0x14;
const TAG_IA5_STRING: u8 = 0x16;
const TAG_UTC_TIME: u8 = 0x17;
const TAG_GENERALIZED_TIME: u8 = 0x18;
const TAG_UNIVERSAL_STRING: u8 = 0x1c;
const TAG_BMP_STRING: u8 = 0x1e;
const TAG_SEQUENCE: u8 = 0x30;
const TAG_SET: u8 = 0x31;

struct Tlv<'a> {
    tag: u8,
    body: &'a [u8],
    raw: &'a [u8],
}

struct Der<'a> {
    rest: &'a [u8],
}

impl<'a> Der<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { rest: bytes }
    }

    fn is_empty(&self) -> bool {
        self.rest.is_empty()
    }

    fn next(&mut self) -> Result<Tlv<'a>, String> {
        let buf = self.rest;
        let truncated = || "truncated DER element".to_string();
        let tag = *buf.first().ok_or_else(truncated)?;
        if tag & 0x1f == 0x1f {
            return Err("multi-byte DER tags are not supported".to_string());
        }
        let first = *buf.get(1).ok_or_else(truncated)? as usize;
        let (header, len) = if first < 0x80 {
            (2, first)
        } else {
            let count = first & 0x7f;
            if count == 0 || count > 4 {
                return Err("unsupported DER length encoding".to_string());
            }
            let bytes = buf.get(2..2 + count).ok_or_else(truncated)?;
            let len = bytes.iter().fold(0usize, |acc, &b| (acc << 8) | b as usize);
            if bytes[0] == 0 || len < 0x80 {
                return Err("non-minimal DER length encoding".to_string());
            }
            (2 + count, len)
        };
        let end = header.checked_add(len).ok_or_else(truncated)?;
        let raw = buf.get(..end).ok_or_else(truncated)?;
        self.rest = &buf[end..];
        Ok(Tlv {
            tag,
            body: &raw[header..],
            raw,
        })
    }

    fn expect(&mut self, tag: u8, what: &str) -> Result<Tlv<'a>, String> {
        let tlv = self.next().map_err(|e| format!("{what}: {e}"))?;
        if tlv.tag != tag {
            return Err(format!(
                "{what}: expected DER tag 0x{tag:02x}, got 0x{:02x}",
                tlv.tag
            ));
        }
        Ok(tlv)
    }

    fn optional(&mut self, tag: u8) -> Result<Option<Tlv<'a>>, String> {
        if self.rest.first() == Some(&tag) {
            self.next().map(Some)
        } else {
            Ok(None)
        }
    }

    fn finish(&self, what: &str) -> Result<(), String> {
        if self.is_empty() {
            Ok(())
        } else {
            Err(format!("{what}: unexpected trailing DER data"))
        }
    }
}

/// Reads a non-negative, minimally encoded INTEGER and returns its magnitude bytes.
fn parse_unsigned_integer<'a>(der: &mut Der<'a>, what: &str) -> Result<&'a [u8], String> {
    let body = der.expect(TAG_INTEGER, what)?.body;
    match body {
        [] => Err(format!("{what}: empty INTEGER")),
        [first, ..] if first & 0x80 != 0 => Err(format!("{what}: negative INTEGER")),
        [0] => Ok(&[]),
        [0, second, ..] if second & 0x80 == 0 => Err(format!("{what}: non-minimal INTEGER")),
        [0, magnitude @ ..] => Ok(magnitude),
        magnitude => Ok(magnitude),
    }
}

/// Reads a BIT STRING that holds whole octets (signatures and public keys).
fn parse_octet_bit_string<'a>(der: &mut Der<'a>, what: &str) -> Result<&'a [u8], String> {
    match der.expect(TAG_BIT_STRING, what)?.body {
        [0, bits @ ..] => Ok(bits),
        _ => Err(format!("{what}: BIT STRING must hold whole octets")),
    }
}

fn parse_boolean(body: &[u8]) -> Result<bool, String> {
    match body {
        [0x00] => Ok(false),
        [0xff] => Ok(true),
        _ => Err("invalid DER BOOLEAN".to_string()),
    }
}

fn parse_oid(body: &[u8]) -> Result<String, String> {
    if body.last().is_none_or(|b| b & 0x80 != 0) {
        return Err("truncated OBJECT IDENTIFIER".to_string());
    }
    let mut arcs: Vec<u64> = Vec::new();
    let mut arc = 0u64;
    for &b in body {
        if arc >> 57 != 0 {
            return Err("OBJECT IDENTIFIER arc is too large".to_string());
        }
        arc = (arc << 7) | (b & 0x7f) as u64;
        if b & 0x80 == 0 {
            if arcs.is_empty() {
                let root = (arc / 40).min(2);
                arcs.push(root);
                arc -= root * 40;
            }
            arcs.push(arc);
            arc = 0;
        }
    }
    let text: Vec<String> = arcs.iter().map(u64::to_string).collect();
    Ok(text.join("."))
}

fn parse_directory_string(tlv: &Tlv) -> Option<String> {
    match tlv.tag {
        TAG_UTF8_STRING | TAG_PRINTABLE_STRING | TAG_IA5_STRING | TAG_NUMERIC_STRING => {
            String::from_utf8(tlv.body.to_vec()).ok()
        }
        TAG_TELETEX_STRING => Some(tlv.body.iter().map(|&b| b as char).collect()),
        TAG_BMP_STRING if tlv.body.len().is_multiple_of(2) => {
            let units: Vec<u16> = tlv
                .body
                .chunks_exact(2)
                .map(|c| u16::from_be_bytes([c[0], c[1]]))
                .collect();
            String::from_utf16(&units).ok()
        }
        TAG_UNIVERSAL_STRING if tlv.body.len().is_multiple_of(4) => tlv
            .body
            .chunks_exact(4)
            .map(|c| char::from_u32(u32::from_be_bytes([c[0], c[1], c[2], c[3]])))
            .collect(),
        _ => None,
    }
}

/// Days since 1970-01-01 in the proleptic Gregorian calendar.
fn days_from_civil(year: i64, month: i64, day: i64) -> i64 {
    let y = if month <= 2 { year - 1 } else { year };
    let era = y.div_euclid(400);
    let year_of_era = y.rem_euclid(400);
    let day_of_year = (153 * ((month + 9) % 12) + 2) / 5 + day - 1;
    let day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
    era * 146_097 + day_of_era - 719_468
}

fn civil_from_days(days: i64) -> (i64, i64, i64) {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    (year, month, day)
}

/// Parses RFC 5280 UTCTime (`YYMMDDHHMMSSZ`) or GeneralizedTime (`YYYYMMDDHHMMSSZ`).
fn parse_time(tlv: &Tlv) -> Result<i64, String> {
    let invalid = || "invalid certificate validity time".to_string();
    let year_digits = match tlv.tag {
        TAG_UTC_TIME => 2,
        TAG_GENERALIZED_TIME => 4,
        _ => return Err(invalid()),
    };
    let digits = tlv.body.strip_suffix(b"Z").ok_or_else(invalid)?;
    if digits.len() != year_digits + 10 || !digits.iter().all(u8::is_ascii_digit) {
        return Err(invalid());
    }
    let number = |range: &[u8]| range.iter().fold(0i64, |n, d| n * 10 + (d - b'0') as i64);
    let (year_part, rest) = digits.split_at(year_digits);
    let year = match (year_digits, number(year_part)) {
        (2, y) if y < 50 => 2000 + y,
        (2, y) => 1900 + y,
        (_, y) => y,
    };
    let mut fields = rest.chunks_exact(2).map(number);
    let mut field = |min: i64, max: i64| {
        fields
            .next()
            .filter(|v| (min..=max).contains(v))
            .ok_or_else(invalid)
    };
    let (month, day) = (field(1, 12)?, field(1, 31)?);
    let (hour, minute, second) = (field(0, 23)?, field(0, 59)?, field(0, 59)?);
    let days = days_from_civil(year, month, day);
    if civil_from_days(days) != (year, month, day) {
        return Err(invalid());
    }
    Ok(days * 86_400 + hour * 3600 + minute * 60 + second)
}

fn format_unix_time(unix: i64) -> String {
    let (year, month, day) = civil_from_days(unix.div_euclid(86_400));
    let secs = unix.rem_euclid(86_400);
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z",
        secs / 3600,
        secs / 60 % 60,
        secs % 60
    )
}

fn der_tlv(tag: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![tag];
    if body.len() < 0x80 {
        out.push(body.len() as u8);
    } else {
        let len_bytes = body.len().to_be_bytes();
        let skip = len_bytes.iter().take_while(|&&b| b == 0).count();
        out.push(0x80 | (len_bytes.len() - skip) as u8);
        out.extend_from_slice(&len_bytes[skip..]);
    }
    out.extend_from_slice(body);
    out
}

fn der_unsigned_integer(magnitude: &[u8]) -> Vec<u8> {
    let skip = magnitude.iter().take_while(|&&b| b == 0).count();
    let trimmed = &magnitude[skip..];
    let mut body = Vec::with_capacity(trimmed.len() + 1);
    if trimmed.first().is_none_or(|b| b & 0x80 != 0) {
        body.push(0);
    }
    body.extend_from_slice(trimmed);
    der_tlv(TAG_INTEGER, &body)
}

// ============================================================================
// RFC 5280 X.509 v3 Certificate Model + Parser
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SigAlg {
    Ed25519,
    Ecdsa(HashAlg),
    RsaPkcs1(HashAlg),
    RsaPss(HashAlg),
    /// Parsed but never accepted for verification (for example SHA-1 signatures).
    Unsupported(String),
}

impl SigAlg {
    pub fn name(&self) -> String {
        match self {
            SigAlg::Ed25519 => "Ed25519".to_string(),
            SigAlg::Ecdsa(h) => format!("ECDSA-{}", h.name()),
            SigAlg::RsaPkcs1(h) => format!("RSA-PKCS1-{}", h.name()),
            SigAlg::RsaPss(h) => format!("RSA-PSS-{}", h.name()),
            SigAlg::Unsupported(oid) => format!("unsupported({oid})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Spki {
    Ed25519([u8; 32]),
    EcdsaP256([u8; 65]),
    EcdsaP384([u8; 97]),
    Rsa { n: BigUint, e: BigUint },
    Other(String),
}

impl Spki {
    /// Verifies `signature` over `msg`, rejecting algorithm and key type mismatches.
    pub fn verify(&self, alg: &SigAlg, msg: &[u8], signature: &[u8]) -> Result<(), String> {
        let valid = match (self, alg) {
            (Spki::Ed25519(pk), SigAlg::Ed25519) => <&[u8; 64]>::try_from(signature)
                .is_ok_and(|sig| ed25519_verify(pk, msg, sig)),
            (Spki::EcdsaP256(pk), SigAlg::Ecdsa(hash)) => {
                p256().ecdsa_verify(pk, &hash.digest(msg), signature)
            }
            (Spki::EcdsaP384(pk), SigAlg::Ecdsa(hash)) => {
                p384_ecdsa_verify(pk, *hash, msg, signature)
            }
            (Spki::Rsa { n, e }, SigAlg::RsaPkcs1(hash)) => {
                rsa_pkcs1v15_verify(n, e, *hash, msg, signature)
            }
            (Spki::Rsa { n, e }, SigAlg::RsaPss(hash)) => {
                rsa_pss_verify(n, e, *hash, msg, signature)
            }
            _ => {
                return Err(format!(
                    "signature algorithm {} does not match the signer's {} key",
                    alg.name(),
                    self.kind()
                ));
            }
        };
        if valid {
            Ok(())
        } else {
            Err(format!("{} signature verification failed", alg.name()))
        }
    }

    fn kind(&self) -> &str {
        match self {
            Spki::Ed25519(_) => "Ed25519",
            Spki::EcdsaP256(_) => "ECDSA P-256",
            Spki::EcdsaP384(_) => "ECDSA P-384",
            Spki::Rsa { .. } => "RSA",
            Spki::Other(oid) => oid,
        }
    }
}

/// An attribute value prepared for comparison (RFC 5280 §7.1).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum DnValue {
    /// Whitespace runs collapsed, ends trimmed, and lowercased. The string type is not compared.
    Text(String),
    /// A value that is not a directory string: its complete DER encoding.
    Raw(Vec<u8>),
}

/// One RelativeDistinguishedName: its `(attribute OID, value)` pairs in sorted order, because
/// an RDN is a set.
type Rdn = Vec<(String, DnValue)>;

/// Parses a Name into its ordered RDNs.
fn parse_dn(name_body: &[u8]) -> Result<Vec<Rdn>, String> {
    let mut rdns = Der::new(name_body);
    let mut dn = Vec::new();
    while !rdns.is_empty() {
        let mut attributes = Der::new(rdns.expect(TAG_SET, "distinguished name")?.body);
        let mut rdn: Rdn = Vec::new();
        while !attributes.is_empty() {
            let mut atv = Der::new(attributes.expect(TAG_SEQUENCE, "name attribute")?.body);
            let oid = parse_oid(atv.expect(TAG_OID, "name attribute type")?.body)?;
            let value = atv.next()?;
            let prepared = match parse_directory_string(&value) {
                Some(text) => {
                    let words: Vec<&str> = text.split_whitespace().collect();
                    DnValue::Text(words.join(" ").to_lowercase())
                }
                None => DnValue::Raw(value.raw.to_vec()),
            };
            rdn.push((oid, prepared));
        }
        rdn.sort();
        dn.push(rdn);
    }
    Ok(dn)
}

/// RFC 5280 §4.2.1.10 constraints. DNS, IP, and directory names are matched. Any other
/// constrained form rejects certificates that carry a name of that form.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct NameConstraints {
    permitted: GeneralSubtrees,
    excluded: GeneralSubtrees,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct GeneralSubtrees {
    dns: Vec<String>,
    /// Address bytes followed by mask bytes.
    ip: Vec<Vec<u8>>,
    directory: Vec<Vec<Rdn>>,
    /// GeneralName tags of constraints that are not evaluated.
    unevaluated: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X509Cert {
    pub der: Vec<u8>,
    pub tbs_raw: Vec<u8>,
    pub sig_alg: SigAlg,
    pub signature: Vec<u8>,
    pub issuer_raw: Vec<u8>,
    pub subject_raw: Vec<u8>,
    pub subject_cn: String,
    pub not_before_unix: i64,
    pub not_after_unix: i64,
    pub spki: Spki,
    pub has_san: bool,
    pub san_dns: Vec<String>,
    pub san_ips: Vec<IpAddr>,
    pub is_ca: bool,
    pub path_len: Option<u64>,
    /// OCSP responders from the Authority Information Access extension.
    pub ocsp_urls: Vec<String>,
    /// CRL Distribution Point URIs.
    pub crl_urls: Vec<String>,
    /// Serial number without leading zero bytes.
    pub serial: Vec<u8>,
    /// The subjectPublicKey BIT STRING contents, which OCSP hashes to identify an issuer.
    public_key_bits: Vec<u8>,
    subject_dn: Vec<Rdn>,
    san_directory: Vec<Vec<Rdn>>,
    /// GeneralName tags in the SAN that are neither DNS, IP, nor directory names.
    san_other_tags: Vec<u8>,
    /// The first keyUsage octet. `None` when the extension is absent, which places no restriction.
    key_usage: Option<u8>,
    ext_key_usage: Option<Vec<String>>,
    name_constraints: Option<NameConstraints>,
    unhandled_critical: Option<String>,
}

const OID_COMMON_NAME: &str = "2.5.4.3";
const OID_KEY_USAGE: &str = "2.5.29.15";
const OID_SUBJECT_ALT_NAME: &str = "2.5.29.17";
const OID_BASIC_CONSTRAINTS: &str = "2.5.29.19";
const OID_NAME_CONSTRAINTS: &str = "2.5.29.30";
const OID_CRL_DISTRIBUTION_POINTS: &str = "2.5.29.31";
const OID_CERTIFICATE_POLICIES: &str = "2.5.29.32";
const OID_EXTENDED_KEY_USAGE: &str = "2.5.29.37";
const OID_EKU_ANY: &str = "2.5.29.37.0";
const OID_EKU_SERVER_AUTH: &str = "1.3.6.1.5.5.7.3.1";
const OID_EKU_CLIENT_AUTH: &str = "1.3.6.1.5.5.7.3.2";
const OID_EKU_OCSP_SIGNING: &str = "1.3.6.1.5.5.7.3.9";
const OID_AUTHORITY_INFO_ACCESS: &str = "1.3.6.1.5.5.7.1.1";
const OID_ACCESS_METHOD_OCSP: &str = "1.3.6.1.5.5.7.48.1";

// keyUsage bits, counted from the most significant bit of the first octet.
const KEY_USAGE_DIGITAL_SIGNATURE: u8 = 0x80;
const KEY_USAGE_KEY_CERT_SIGN: u8 = 0x04;
const KEY_USAGE_CRL_SIGN: u8 = 0x02;

fn parse_sig_alg(body: &[u8]) -> Result<SigAlg, String> {
    let mut der = Der::new(body);
    let oid = parse_oid(der.expect(TAG_OID, "signature algorithm")?.body)?;
    Ok(match oid.as_str() {
        "1.3.101.112" => SigAlg::Ed25519,
        "1.2.840.10045.4.3.2" => SigAlg::Ecdsa(HashAlg::Sha256),
        "1.2.840.10045.4.3.3" => SigAlg::Ecdsa(HashAlg::Sha384),
        "1.2.840.10045.4.3.4" => SigAlg::Ecdsa(HashAlg::Sha512),
        "1.2.840.113549.1.1.11" => SigAlg::RsaPkcs1(HashAlg::Sha256),
        "1.2.840.113549.1.1.12" => SigAlg::RsaPkcs1(HashAlg::Sha384),
        "1.2.840.113549.1.1.13" => SigAlg::RsaPkcs1(HashAlg::Sha512),
        "1.2.840.113549.1.1.10" => match parse_pss_params(&mut der)? {
            Some(hash) => SigAlg::RsaPss(hash),
            None => SigAlg::Unsupported(oid),
        },
        _ => SigAlg::Unsupported(oid),
    })
}

/// Reads RSASSA-PSS-params. Returns the hash only for the supported profile: MGF1 with the
/// same hash and a salt as long as the digest.
fn parse_pss_params(der: &mut Der) -> Result<Option<HashAlg>, String> {
    let Some(params) = der.optional(TAG_SEQUENCE)? else {
        return Ok(None);
    };
    let mut fields = Der::new(params.body);
    let (Some(hash_field), Some(mgf_field), Some(salt_field)) =
        (fields.optional(0xa0)?, fields.optional(0xa1)?, fields.optional(0xa2)?)
    else {
        return Ok(None);
    };
    let algorithm = |body| -> Result<(String, Der), String> {
        let mut alg = Der::new(Der::new(body).expect(TAG_SEQUENCE, "PSS algorithm")?.body);
        let oid = parse_oid(alg.expect(TAG_OID, "PSS algorithm")?.body)?;
        Ok((oid, alg))
    };
    let hash = HashAlg::from_oid(&algorithm(hash_field.body)?.0);
    let (mgf_oid, mgf_params) = algorithm(mgf_field.body)?;
    let mgf_hash = HashAlg::from_oid(&algorithm(mgf_params.rest)?.0);
    let salt_len = parse_unsigned_integer(&mut Der::new(salt_field.body), "PSS salt length")?;
    Ok(hash.filter(|h| {
        mgf_oid == "1.2.840.113549.1.1.8"
            && mgf_hash == Some(*h)
            && salt_len == [h.output_len() as u8]
            && fields.is_empty()
    }))
}

fn parse_spki(body: &[u8]) -> Result<Spki, String> {
    let mut der = Der::new(body);
    let mut alg = Der::new(der.expect(TAG_SEQUENCE, "public key algorithm")?.body);
    let key = parse_octet_bit_string(&mut der, "public key")?;
    der.finish("SubjectPublicKeyInfo")?;
    let oid = parse_oid(alg.expect(TAG_OID, "public key algorithm")?.body)?;
    let bad_key = |_| format!("malformed public key for algorithm {oid}");
    match oid.as_str() {
        "1.3.101.112" => key.try_into().map(Spki::Ed25519).map_err(bad_key),
        "1.2.840.113549.1.1.1" => {
            let mut outer = Der::new(key);
            let mut rsa = Der::new(outer.expect(TAG_SEQUENCE, "RSA public key")?.body);
            outer.finish("RSA public key")?;
            let n = BigUint::from_be_bytes(parse_unsigned_integer(&mut rsa, "RSA modulus")?);
            let e = BigUint::from_be_bytes(parse_unsigned_integer(&mut rsa, "RSA exponent")?);
            rsa.finish("RSA public key")?;
            Ok(Spki::Rsa { n, e })
        }
        "1.2.840.10045.2.1" => {
            match parse_oid(alg.expect(TAG_OID, "EC named curve")?.body)?.as_str() {
                "1.2.840.10045.3.1.7" => key.try_into().map(Spki::EcdsaP256).map_err(bad_key),
                "1.3.132.0.34" => key.try_into().map(Spki::EcdsaP384).map_err(bad_key),
                curve => Ok(Spki::Other(curve.to_string())),
            }
        }
        _ => Ok(Spki::Other(oid)),
    }
}

/// The last commonName in a Name, or an empty string.
fn parse_common_name(name_body: &[u8]) -> Result<String, String> {
    let mut common_name = String::new();
    let mut rdns = Der::new(name_body);
    while !rdns.is_empty() {
        let mut attributes = Der::new(rdns.expect(TAG_SET, "distinguished name")?.body);
        while !attributes.is_empty() {
            let mut atv = Der::new(attributes.expect(TAG_SEQUENCE, "name attribute")?.body);
            let oid = parse_oid(atv.expect(TAG_OID, "name attribute type")?.body)?;
            let value = atv.next()?;
            if oid == OID_COMMON_NAME
                && let Some(text) = parse_directory_string(&value)
            {
                common_name = text;
            }
        }
    }
    Ok(common_name)
}

const GENERAL_NAME_DNS: u8 = 0x82;
const GENERAL_NAME_DIRECTORY: u8 = 0xa4;
const GENERAL_NAME_URI: u8 = 0x86;
const GENERAL_NAME_IP: u8 = 0x87;

fn parse_ascii_dns(body: &[u8]) -> Result<String, String> {
    if body.is_ascii() {
        Ok(String::from_utf8_lossy(body).to_ascii_lowercase())
    } else {
        Err("dNSName is not an IA5String".to_string())
    }
}

fn parse_ip_bytes(body: &[u8]) -> Result<IpAddr, String> {
    if let Ok(v4) = <[u8; 4]>::try_from(body) {
        return Ok(IpAddr::from(v4));
    }
    <[u8; 16]>::try_from(body)
        .map(IpAddr::from)
        .map_err(|_| "iPAddress must hold 4 or 16 bytes".to_string())
}

fn ip_octets(ip: &IpAddr) -> Vec<u8> {
    match ip {
        IpAddr::V4(v4) => v4.octets().to_vec(),
        IpAddr::V6(v6) => v6.octets().to_vec(),
    }
}

/// Reads the Name inside a `directoryName [4]` GeneralName.
fn parse_directory_name(body: &[u8]) -> Result<Vec<Rdn>, String> {
    let mut der = Der::new(body);
    let name = der.expect(TAG_SEQUENCE, "directoryName")?;
    der.finish("directoryName")?;
    parse_dn(name.body)
}

/// The URIs in a sequence of GeneralNames.
fn parse_uris(general_names: &[u8]) -> Result<Vec<String>, String> {
    let mut names = Der::new(general_names);
    let mut uris = Vec::new();
    while !names.is_empty() {
        let name = names.next()?;
        if name.tag == GENERAL_NAME_URI {
            uris.push(String::from_utf8(name.body.to_vec()).map_err(|_| "URI is not ASCII")?);
        }
    }
    Ok(uris)
}

fn parse_ocsp_urls(authority_info_access: &[u8]) -> Result<Vec<String>, String> {
    let seq = Der::new(authority_info_access).expect(TAG_SEQUENCE, "authorityInfoAccess")?;
    let mut descriptions = Der::new(seq.body);
    let mut urls = Vec::new();
    while !descriptions.is_empty() {
        let mut access = Der::new(descriptions.expect(TAG_SEQUENCE, "accessDescription")?.body);
        if parse_oid(access.expect(TAG_OID, "accessMethod")?.body)? == OID_ACCESS_METHOD_OCSP {
            urls.extend(parse_uris(access.rest)?);
        }
    }
    Ok(urls)
}

/// The fullName URIs of a DistributionPointName. Names relative to the CRL issuer hold none.
fn parse_distribution_point_uris(name: &[u8]) -> Result<Vec<String>, String> {
    match Der::new(name).optional(0xa0)? {
        Some(full_name) => parse_uris(full_name.body),
        None => Ok(Vec::new()),
    }
}

fn parse_crl_urls(distribution_points: &[u8]) -> Result<Vec<String>, String> {
    let seq = Der::new(distribution_points).expect(TAG_SEQUENCE, "cRLDistributionPoints")?;
    let mut points = Der::new(seq.body);
    let mut urls = Vec::new();
    while !points.is_empty() {
        let mut point = Der::new(points.expect(TAG_SEQUENCE, "distributionPoint")?.body);
        if let Some(name) = point.optional(0xa0)? {
            urls.extend(parse_distribution_point_uris(name.body)?);
        }
    }
    Ok(urls)
}

struct Extension<'a> {
    oid: String,
    critical: bool,
    value: &'a [u8],
}

/// Reads an `Extensions` sequence body and rejects duplicates.
fn parse_extension_list(body: &[u8]) -> Result<Vec<Extension<'_>>, String> {
    let mut list = Der::new(body);
    let mut extensions: Vec<Extension> = Vec::new();
    while !list.is_empty() {
        let mut ext = Der::new(list.expect(TAG_SEQUENCE, "extension")?.body);
        let oid = parse_oid(ext.expect(TAG_OID, "extension identifier")?.body)?;
        let critical = match ext.optional(TAG_BOOLEAN)? {
            Some(flag) => parse_boolean(flag.body)?,
            None => false,
        };
        let value = ext.expect(TAG_OCTET_STRING, "extension value")?.body;
        if extensions.iter().any(|seen| seen.oid == oid) {
            return Err(format!("duplicate certificate extension {oid}"));
        }
        extensions.push(Extension {
            oid,
            critical,
            value,
        });
    }
    Ok(extensions)
}

impl GeneralSubtrees {
    fn parse(body: &[u8]) -> Result<Self, String> {
        let mut subtrees = Self::default();
        let mut der = Der::new(body);
        while !der.is_empty() {
            let mut subtree = Der::new(der.expect(TAG_SEQUENCE, "name constraint")?.body);
            let base = subtree.next()?;
            subtree.finish("name constraint with minimum or maximum")?;
            match base.tag {
                GENERAL_NAME_DNS => subtrees.dns.push(parse_ascii_dns(base.body)?),
                GENERAL_NAME_IP if matches!(base.body.len(), 8 | 32) => {
                    subtrees.ip.push(base.body.to_vec());
                }
                GENERAL_NAME_IP => {
                    return Err("iPAddress constraint must hold an address and a mask".to_string());
                }
                GENERAL_NAME_DIRECTORY => {
                    subtrees.directory.push(parse_directory_name(base.body)?);
                }
                other => subtrees.unevaluated.push(other),
            }
        }
        Ok(subtrees)
    }

    fn contains_dns(&self, name: &str) -> bool {
        self.dns.iter().any(|constraint| {
            constraint.is_empty()
                || name == constraint
                || name.strip_suffix(constraint.as_str()).is_some_and(|prefix| {
                    prefix.ends_with('.') || (constraint.starts_with('.') && !prefix.is_empty())
                })
        })
    }

    fn contains_ip(&self, ip: &IpAddr) -> bool {
        let octets = ip_octets(ip);
        self.ip.iter().any(|constraint| {
            let (network, mask) = constraint.split_at(constraint.len() / 2);
            network.len() == octets.len()
                && (0..octets.len()).all(|i| octets[i] & mask[i] == network[i] & mask[i])
        })
    }

    /// A name is inside a subtree when the subtree's RDNs are a prefix of the name's RDNs.
    fn contains_directory(&self, name: &[Rdn]) -> bool {
        self.directory.iter().any(|subtree| name.starts_with(subtree))
    }
}

impl NameConstraints {
    fn parse(body: &[u8]) -> Result<Self, String> {
        let mut der = Der::new(Der::new(body).expect(TAG_SEQUENCE, "nameConstraints")?.body);
        let mut subtrees = |tag| match der.optional(tag)? {
            Some(field) => GeneralSubtrees::parse(field.body),
            None => Ok(GeneralSubtrees::default()),
        };
        Ok(Self {
            permitted: subtrees(0xa0)?,
            excluded: subtrees(0xa1)?,
        })
    }

    fn allows_dns(&self, name: &str) -> bool {
        !self.excluded.contains_dns(name)
            && (self.permitted.dns.is_empty() || self.permitted.contains_dns(name))
    }

    fn allows_ip(&self, ip: &IpAddr) -> bool {
        !self.excluded.contains_ip(ip)
            && (self.permitted.ip.is_empty() || self.permitted.contains_ip(ip))
    }

    fn allows_directory(&self, name: &[Rdn]) -> bool {
        !self.excluded.contains_directory(name)
            && (self.permitted.directory.is_empty() || self.permitted.contains_directory(name))
    }

    /// Checks every name in one certificate, and returns the first one that is not allowed.
    fn check(&self, cert: &X509Cert) -> Result<(), String> {
        if let Some(name) = cert.san_dns.iter().find(|name| !self.allows_dns(name)) {
            return Err(name.clone());
        }
        if let Some(ip) = cert.san_ips.iter().find(|ip| !self.allows_ip(ip)) {
            return Err(ip.to_string());
        }
        let subject = Some(&cert.subject_dn).filter(|dn| !dn.is_empty());
        if subject
            .into_iter()
            .chain(&cert.san_directory)
            .any(|dn| !self.allows_directory(dn))
        {
            return Err(cert.label());
        }
        let unevaluated = |tag| {
            self.permitted.unevaluated.contains(tag) || self.excluded.unevaluated.contains(tag)
        };
        match cert.san_other_tags.iter().find(|tag| unevaluated(tag)) {
            Some(tag) => Err(format!("{} (GeneralName tag 0x{tag:02x})", cert.label())),
            None => Ok(()),
        }
    }
}

/// The name a client intends to reach, normalized for matching.
enum ServerName {
    Dns(String),
    Ip(IpAddr),
}

impl ServerName {
    fn parse(hostname: &str) -> Result<Self, String> {
        let trimmed = hostname.trim_start_matches('[').trim_end_matches(']');
        if let Ok(ip) = trimmed.parse::<IpAddr>() {
            return Ok(ServerName::Ip(ip));
        }
        let name = hostname.strip_suffix('.').unwrap_or(hostname).to_ascii_lowercase();
        let valid_label = |label: &str| {
            !label.is_empty()
                && label
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
        };
        if name.split('.').all(valid_label) {
            Ok(ServerName::Dns(name))
        } else {
            Err(format!("'{hostname}' is not a valid server hostname"))
        }
    }
}

/// What a certificate chain is verified for.
enum Purpose<'a> {
    ServerAuth(&'a ServerName),
    ClientAuth,
}

impl Purpose<'_> {
    fn ext_key_usage(&self) -> &'static str {
        match self {
            Purpose::ServerAuth(_) => OID_EKU_SERVER_AUTH,
            Purpose::ClientAuth => OID_EKU_CLIENT_AUTH,
        }
    }

    fn describe(&self) -> &'static str {
        match self {
            Purpose::ServerAuth(_) => "TLS server authentication",
            Purpose::ClientAuth => "TLS client authentication",
        }
    }
}

/// RFC 6125 §6.4.3: a `*` matches exactly one left-most label.
fn dns_pattern_matches(pattern: &str, host: &str) -> bool {
    let pattern = pattern.to_ascii_lowercase();
    match pattern.strip_prefix("*.") {
        Some(parent) => host
            .split_once('.')
            .is_some_and(|(_, host_parent)| parent.contains('.') && host_parent == parent),
        None => pattern == host,
    }
}

/// INTEGER contents without leading zero bytes, so equal serials always compare equal.
fn serial_magnitude(body: &[u8]) -> Vec<u8> {
    body.iter().copied().skip_while(|&b| b == 0).collect()
}

impl X509Cert {
    pub fn parse(der: &[u8]) -> Result<Self, String> {
        let mut outer = Der::new(der);
        let mut cert = Der::new(outer.expect(TAG_SEQUENCE, "certificate")?.body);
        outer.finish("certificate")?;
        let tbs = cert.expect(TAG_SEQUENCE, "TBSCertificate")?;
        let outer_alg = cert.expect(TAG_SEQUENCE, "signatureAlgorithm")?;
        let signature = parse_octet_bit_string(&mut cert, "signatureValue")?;
        cert.finish("certificate")?;

        let mut fields = Der::new(tbs.body);
        fields.optional(0xa0)?; // version
        let serial = fields.expect(TAG_INTEGER, "serialNumber")?.body;
        let inner_alg = fields.expect(TAG_SEQUENCE, "TBSCertificate signature")?;
        if inner_alg.raw != outer_alg.raw {
            return Err("certificate signature algorithms disagree".to_string());
        }
        let issuer = fields.expect(TAG_SEQUENCE, "issuer")?;
        let mut validity = Der::new(fields.expect(TAG_SEQUENCE, "validity")?.body);
        let not_before_unix = parse_time(&validity.next()?)?;
        let not_after_unix = parse_time(&validity.next()?)?;
        let subject = fields.expect(TAG_SEQUENCE, "subject")?;
        let spki_body = fields.expect(TAG_SEQUENCE, "SubjectPublicKeyInfo")?.body;
        let spki = parse_spki(spki_body)?;
        let mut spki_fields = Der::new(spki_body);
        spki_fields.next()?; // algorithm
        let public_key_bits = parse_octet_bit_string(&mut spki_fields, "public key")?;
        fields.optional(0x81)?; // issuerUniqueID
        fields.optional(0x82)?; // subjectUniqueID

        let mut parsed = Self {
            der: der.to_vec(),
            tbs_raw: tbs.raw.to_vec(),
            sig_alg: parse_sig_alg(outer_alg.body)?,
            signature: signature.to_vec(),
            issuer_raw: issuer.raw.to_vec(),
            subject_raw: subject.raw.to_vec(),
            subject_cn: parse_common_name(subject.body)?,
            not_before_unix,
            not_after_unix,
            spki,
            has_san: false,
            san_dns: Vec::new(),
            san_ips: Vec::new(),
            is_ca: false,
            path_len: None,
            ocsp_urls: Vec::new(),
            crl_urls: Vec::new(),
            serial: serial_magnitude(serial),
            public_key_bits: public_key_bits.to_vec(),
            subject_dn: parse_dn(subject.body)?,
            san_directory: Vec::new(),
            san_other_tags: Vec::new(),
            key_usage: None,
            ext_key_usage: None,
            name_constraints: None,
            unhandled_critical: None,
        };
        if let Some(wrapper) = fields.optional(0xa3)? {
            let list = Der::new(wrapper.body).expect(TAG_SEQUENCE, "extensions")?;
            parsed.parse_extensions(list.body)?;
        }
        fields.finish("TBSCertificate")?;
        Ok(parsed)
    }

    fn parse_extensions(&mut self, body: &[u8]) -> Result<(), String> {
        for Extension {
            oid,
            critical,
            value,
        } in parse_extension_list(body)?
        {
            match oid.as_str() {
                OID_BASIC_CONSTRAINTS => {
                    let seq = Der::new(value).expect(TAG_SEQUENCE, "basicConstraints")?;
                    let mut fields = Der::new(seq.body);
                    if let Some(flag) = fields.optional(TAG_BOOLEAN)? {
                        self.is_ca = parse_boolean(flag.body)?;
                    }
                    if !fields.is_empty() {
                        let len = parse_unsigned_integer(&mut fields, "pathLenConstraint")?;
                        if len.len() > 4 {
                            return Err("pathLenConstraint is too large".to_string());
                        }
                        self.path_len =
                            Some(len.iter().fold(0u64, |acc, &b| (acc << 8) | b as u64));
                    }
                }
                OID_KEY_USAGE => {
                    let bits = Der::new(value).expect(TAG_BIT_STRING, "keyUsage")?.body;
                    self.key_usage = Some(bits.get(1).copied().unwrap_or(0));
                }
                OID_EXTENDED_KEY_USAGE => {
                    let seq = Der::new(value).expect(TAG_SEQUENCE, "extKeyUsage")?;
                    let mut list = Der::new(seq.body);
                    let mut purposes = Vec::new();
                    while !list.is_empty() {
                        purposes.push(parse_oid(list.expect(TAG_OID, "extKeyUsage")?.body)?);
                    }
                    self.ext_key_usage = Some(purposes);
                }
                OID_SUBJECT_ALT_NAME => {
                    self.has_san = true;
                    let seq = Der::new(value).expect(TAG_SEQUENCE, "subjectAltName")?;
                    let mut names = Der::new(seq.body);
                    while !names.is_empty() {
                        let name = names.next()?;
                        match name.tag {
                            GENERAL_NAME_DNS => self.san_dns.push(parse_ascii_dns(name.body)?),
                            GENERAL_NAME_IP => self.san_ips.push(parse_ip_bytes(name.body)?),
                            GENERAL_NAME_DIRECTORY => {
                                self.san_directory.push(parse_directory_name(name.body)?);
                            }
                            other => self.san_other_tags.push(other),
                        }
                    }
                }
                OID_NAME_CONSTRAINTS => {
                    self.name_constraints = Some(NameConstraints::parse(value)?);
                }
                OID_CERTIFICATE_POLICIES => {}
                _ if critical => self.unhandled_critical = Some(oid),
                // Unusable locations leave the lists empty, which fails a later revocation check.
                OID_AUTHORITY_INFO_ACCESS => {
                    self.ocsp_urls = parse_ocsp_urls(value).unwrap_or_default();
                }
                OID_CRL_DISTRIBUTION_POINTS => {
                    self.crl_urls = parse_crl_urls(value).unwrap_or_default();
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// RFC 6125 matching against SAN entries. The CN is used only without a SAN extension.
    pub fn matches_hostname(&self, hostname: &str) -> bool {
        ServerName::parse(hostname).is_ok_and(|name| self.matches_server_name(&name))
    }

    fn matches_server_name(&self, name: &ServerName) -> bool {
        match name {
            ServerName::Ip(ip) => self.san_ips.contains(ip),
            ServerName::Dns(host) if self.has_san => {
                self.san_dns.iter().any(|p| dns_pattern_matches(p, host))
            }
            ServerName::Dns(host) => dns_pattern_matches(&self.subject_cn, host),
        }
    }

    fn check_validity(&self, now_unix: i64) -> Result<(), String> {
        if now_unix < self.not_before_unix {
            return Err(format!(
                "certificate '{}' is not valid before {}",
                self.label(),
                format_unix_time(self.not_before_unix)
            ));
        }
        if now_unix > self.not_after_unix {
            return Err(format!(
                "certificate '{}' expired at {}",
                self.label(),
                format_unix_time(self.not_after_unix)
            ));
        }
        Ok(())
    }

    /// Whether keyUsage permits every bit in `bits`. An absent extension permits all uses.
    fn allows_key_usage(&self, bits: u8) -> bool {
        self.key_usage.is_none_or(|usage| usage & bits == bits)
    }

    fn check_critical_extensions(&self) -> Result<(), String> {
        match &self.unhandled_critical {
            Some(oid) => Err(format!(
                "certificate '{}' has unsupported critical extension {oid}",
                self.label()
            )),
            None => Ok(()),
        }
    }

    fn check_usage(&self, purpose: &Purpose) -> Result<(), String> {
        self.check_critical_extensions()?;
        let wanted = purpose.ext_key_usage();
        let allowed = self
            .ext_key_usage
            .as_ref()
            .is_none_or(|list| list.iter().any(|oid| oid == wanted || oid == OID_EKU_ANY));
        if !allowed {
            return Err(format!(
                "certificate '{}' is not valid for {}",
                self.label(),
                purpose.describe()
            ));
        }
        Ok(())
    }

    /// Checks that `issuer` is a CA which signed this certificate.
    fn check_issued_by(&self, issuer: &X509Cert) -> Result<(), String> {
        let (label, issuer_label) = (self.label(), issuer.label());
        if self.issuer_raw != issuer.subject_raw {
            return Err(format!("certificate '{label}' was not issued by '{issuer_label}'"));
        }
        if !issuer.is_ca || !issuer.allows_key_usage(KEY_USAGE_KEY_CERT_SIGN) {
            return Err(format!("issuer certificate '{issuer_label}' is not a CA"));
        }
        issuer
            .spki
            .verify(&self.sig_alg, &self.tbs_raw, &self.signature)
            .map_err(|e| format!("certificate '{label}' issued by '{issuer_label}': {e}"))
    }

    fn is_self_issued(&self) -> bool {
        self.issuer_raw == self.subject_raw
    }

    /// A readable name: the CN, or the first SAN entry for certificates without one.
    pub fn label(&self) -> String {
        if !self.subject_cn.is_empty() {
            return self.subject_cn.clone();
        }
        self.san_dns
            .first()
            .cloned()
            .or_else(|| self.san_ips.first().map(IpAddr::to_string))
            .unwrap_or_else(|| "(no common name)".to_string())
    }
}

// ============================================================================
// PEM + Operating System Trust Store
// ============================================================================

const PEM_CERTIFICATE: &str = "CERTIFICATE";
const PEM_CRL: &str = "X509 CRL";
const PEM_PKCS8_KEY: &str = "PRIVATE KEY";
const PEM_SEC1_KEY: &str = "EC PRIVATE KEY";

/// Decodes every PEM block labeled `label`. Text and other blocks between them are ignored.
fn pem_decode(pem: &str, label: &str) -> Result<Vec<Vec<u8>>, String> {
    let (begin, finish) = (format!("-----BEGIN {label}-----"), format!("-----END {label}-----"));
    let mut blocks = Vec::new();
    let mut rest = pem;
    while let Some(start) = rest.find(&begin) {
        let after = &rest[start + begin.len()..];
        let end = after
            .find(&finish)
            .ok_or_else(|| format!("PEM {label} block is missing its END marker"))?;
        blocks.push(base64_decode(&after[..end]).map_err(|e| format!("PEM {label}: {e}"))?);
        rest = &after[end + finish.len()..];
    }
    Ok(blocks)
}

fn pem_encode(label: &str, der: &[u8]) -> String {
    let encoded = base64_encode(der);
    let mut out = format!("-----BEGIN {label}-----\n");
    for (i, c) in encoded.chars().enumerate() {
        if i > 0 && i % 64 == 0 {
            out.push('\n');
        }
        out.push(c);
    }
    out.push_str(&format!("\n-----END {label}-----\n"));
    out
}

/// Decodes every `CERTIFICATE` block to DER. Text between blocks is ignored.
pub fn parse_pem_certs(pem: &str) -> Result<Vec<Vec<u8>>, String> {
    let certs = pem_decode(pem, PEM_CERTIFICATE)?;
    if certs.is_empty() {
        return Err("no PEM certificates found".to_string());
    }
    Ok(certs)
}

pub fn pem_encode_cert(der: &[u8]) -> String {
    pem_encode(PEM_CERTIFICATE, der)
}

pub fn pem_encode_crl(der: &[u8]) -> String {
    pem_encode(PEM_CRL, der)
}

/// Loads trusted roots from PEM. Every certificate must parse.
pub fn parse_root_cas(pem: &str) -> Result<Vec<X509Cert>, String> {
    parse_pem_certs(pem)?
        .iter()
        .map(|der| X509Cert::parse(der))
        .collect()
}

/// Loads the operating system's root CA bundle. When `SSL_CERT_FILE` is set, only that file is
/// used. Individual certificates that do not parse are skipped, so they are never trusted.
pub fn load_system_root_cas() -> Result<Vec<X509Cert>, String> {
    const BUNDLES: [&str; 4] = [
        "/etc/ssl/certs/ca-certificates.crt",
        "/etc/ssl/cert.pem",
        "/etc/pki/tls/certs/ca-bundle.crt",
        "/etc/ssl/ca-bundle.pem",
    ];
    let pem = match std::env::var("SSL_CERT_FILE") {
        Ok(path) if !path.is_empty() => std::fs::read_to_string(&path)
            .map_err(|e| format!("failed to read SSL_CERT_FILE '{path}': {e}"))?,
        _ => BUNDLES
            .iter()
            .find_map(|path| std::fs::read_to_string(path).ok())
            .ok_or_else(|| "no operating system root CA bundle found".to_string())?,
    };
    let roots: Vec<X509Cert> = parse_pem_certs(&pem)?
        .iter()
        .filter_map(|der| X509Cert::parse(der).ok())
        .collect();
    if roots.is_empty() {
        return Err("root CA bundle holds no usable certificates".to_string());
    }
    Ok(roots)
}

/// Roots from `ca_pem`, or from the operating system when it is blank.
pub fn load_root_cas(ca_pem: &str) -> Result<Vec<X509Cert>, String> {
    if ca_pem.trim().is_empty() {
        load_system_root_cas()
    } else {
        parse_root_cas(ca_pem)
    }
}

// ============================================================================
// RFC 5280 §6 Certification Path Building + Validation
// ============================================================================

const MAX_CHAIN_CERTS: usize = 16;
const MAX_PATH_SIGNATURE_CHECKS: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X509VerifyReport {
    pub leaf_subject: String,
    pub root_subject: String,
    /// Certificates on the verified path, including the leaf and the trusted root.
    pub path_subjects: Vec<String>,
    pub leaf_sig_alg: String,
    pub leaf_not_after_unix: i64,
}

impl X509VerifyReport {
    pub fn to_json(&self) -> String {
        let text = |s: &String| JsonValue::String(s.clone());
        format_json(&JsonValue::obj(vec![
            ("valid", JsonValue::Bool(true)),
            ("subject", text(&self.leaf_subject)),
            ("root", text(&self.root_subject)),
            (
                "path",
                JsonValue::Array(self.path_subjects.iter().map(text).collect()),
            ),
            ("signatureAlgorithm", text(&self.leaf_sig_alg)),
            ("notAfterUnix", JsonValue::Int(self.leaf_not_after_unix)),
        ]))
    }
}

struct PathBuilder<'a> {
    supplied: &'a [X509Cert],
    roots: &'a [X509Cert],
    purpose: &'a Purpose<'a>,
    now_unix: i64,
    signature_checks: usize,
    first_error: Option<String>,
}

impl<'a> PathBuilder<'a> {
    /// Extends `path` until it reaches a trusted root. Returns false when no candidate works.
    fn reach_root(&mut self, path: &mut Vec<&'a X509Cert>) -> bool {
        let current = path[path.len() - 1];
        let (roots, supplied) = (self.roots, self.supplied);
        if roots.iter().any(|root| root.der == current.der) {
            return true;
        }
        for root in roots.iter().filter(|r| r.subject_raw == current.issuer_raw) {
            match self.check_issuer(path, root) {
                Ok(()) => {
                    path.push(root);
                    return true;
                }
                Err(e) => self.note(e),
            }
        }
        for issuer in supplied.iter().filter(|c| c.subject_raw == current.issuer_raw) {
            if path.iter().any(|c| c.der == issuer.der) {
                continue;
            }
            match self.check_issuer(path, issuer) {
                Ok(()) => {
                    path.push(issuer);
                    if self.reach_root(path) {
                        return true;
                    }
                    path.pop();
                }
                Err(e) => self.note(e),
            }
        }
        self.note(format!(
            "certificate chain is not anchored in a trusted root CA (no trusted issuer for '{}')",
            current.label()
        ));
        false
    }

    fn note(&mut self, error: String) {
        self.first_error.get_or_insert(error);
    }

    fn check_issuer(&mut self, path: &[&X509Cert], issuer: &X509Cert) -> Result<(), String> {
        let label = issuer.label();
        issuer.check_usage(self.purpose)?;
        issuer.check_validity(self.now_unix)?;
        let intermediates_below = path[1..].iter().filter(|c| !c.is_self_issued()).count() as u64;
        if issuer.path_len.is_some_and(|max| intermediates_below > max) {
            return Err(format!("CA '{label}' path length constraint exceeded"));
        }
        if let Some(constraints) = &issuer.name_constraints {
            self.check_name_constraints(path, constraints)
                .map_err(|name| format!("CA '{label}' does not permit the name '{name}'"))?;
        }
        self.signature_checks += 1;
        if self.signature_checks > MAX_PATH_SIGNATURE_CHECKS {
            return Err("certificate chain requires too many signature checks".to_string());
        }
        path[path.len() - 1].check_issued_by(issuer)
    }

    /// Checks every certificate below the constrained CA, except self-issued intermediates
    /// (RFC 5280 §6.1.3). The requested host is checked as well as the leaf's names, because a
    /// wildcard SAN can cover an excluded host.
    fn check_name_constraints(
        &self,
        path: &[&X509Cert],
        constraints: &NameConstraints,
    ) -> Result<(), String> {
        match self.purpose {
            Purpose::ServerAuth(ServerName::Dns(host)) if !constraints.allows_dns(host) => {
                return Err(host.clone());
            }
            Purpose::ServerAuth(ServerName::Ip(ip)) if !constraints.allows_ip(ip) => {
                return Err(ip.to_string());
            }
            _ => {}
        }
        constraints.check(path[0])?;
        path[1..]
            .iter()
            .filter(|cert| !cert.is_self_issued())
            .try_for_each(|cert| constraints.check(cert))
    }
}

/// Verifies a server certificate chain (leaf first) for `hostname` at `now_unix`.
///
/// Checks the leaf's validity, usage, and hostname, then builds a path to one of `roots`. Every
/// issuer on the path must be a CA inside its validity window, satisfy its path length and name
/// constraints, and have signed the certificate below it. Revocation is a separate step: see
/// [`check_revocation_json`].
pub fn verify_x509_chain(
    chain_der: &[Vec<u8>],
    roots: &[X509Cert],
    hostname: &str,
    now_unix: i64,
) -> Result<X509VerifyReport, String> {
    let server_name = ServerName::parse(hostname)?;
    let certs = parse_chain(chain_der)?;
    let leaf = &certs[0];
    leaf.check_validity(now_unix)?;
    if !leaf.matches_server_name(&server_name) {
        return Err(format!(
            "certificate '{}' is not valid for hostname '{hostname}'",
            leaf.label()
        ));
    }
    build_verified_path(&certs, roots, &Purpose::ServerAuth(&server_name), now_unix)
}

/// Verifies a TLS client certificate chain (leaf first) against the server's client CAs.
///
/// Applies the same path rules as [`verify_x509_chain`]. The leaf's key usage must permit
/// digital signatures, and its extended key usage must permit client authentication.
pub fn verify_x509_client_chain(
    chain_der: &[Vec<u8>],
    client_cas: &[X509Cert],
    now_unix: i64,
) -> Result<X509VerifyReport, String> {
    let certs = parse_chain(chain_der)?;
    let leaf = &certs[0];
    leaf.check_validity(now_unix)?;
    if !leaf.allows_key_usage(KEY_USAGE_DIGITAL_SIGNATURE) {
        return Err(format!(
            "certificate '{}' key usage does not permit digital signatures",
            leaf.label()
        ));
    }
    build_verified_path(&certs, client_cas, &Purpose::ClientAuth, now_unix)
}

/// Parses a leaf-first chain that holds at least one certificate.
fn parse_chain(chain_der: &[Vec<u8>]) -> Result<Vec<X509Cert>, String> {
    if chain_der.is_empty() {
        return Err("certificate chain is empty".to_string());
    }
    if chain_der.len() > MAX_CHAIN_CERTS {
        return Err(format!("certificate chain exceeds {MAX_CHAIN_CERTS} certificates"));
    }
    chain_der.iter().map(|der| X509Cert::parse(der)).collect()
}

fn build_verified_path(
    certs: &[X509Cert],
    roots: &[X509Cert],
    purpose: &Purpose,
    now_unix: i64,
) -> Result<X509VerifyReport, String> {
    let (leaf, supplied) = (&certs[0], &certs[1..]);
    leaf.check_usage(purpose)?;
    let mut builder = PathBuilder {
        supplied,
        roots,
        purpose,
        now_unix,
        signature_checks: 0,
        first_error: None,
    };
    let mut path = vec![leaf];
    if !builder.reach_root(&mut path) {
        return Err(builder
            .first_error
            .unwrap_or_else(|| "certificate chain verification failed".to_string()));
    }
    Ok(X509VerifyReport {
        leaf_subject: leaf.label(),
        root_subject: path[path.len() - 1].label(),
        path_subjects: path.iter().map(|c| c.label()).collect(),
        leaf_sig_alg: leaf.sig_alg.name(),
        leaf_not_after_unix: leaf.not_after_unix,
    })
}

// ============================================================================
// Deterministic X.509 v3 Certificate Minter
// ============================================================================

/// A certificate private key: the algorithm and its 32-byte secret.
#[derive(Clone)]
pub enum CertKey {
    P256([u8; 32]),
    Ed25519([u8; 32]),
}

impl CertKey {
    pub fn sign(&self, msg: &[u8]) -> Result<Vec<u8>, String> {
        match self {
            CertKey::P256(secret) => p256_ecdsa_sign(secret, msg),
            CertKey::Ed25519(seed) => Ok(ed25519_sign(seed, msg).to_vec()),
        }
    }

    /// Whether `cert` certifies this key.
    pub fn matches_cert(&self, cert: &X509Cert) -> bool {
        match (self, &cert.spki) {
            (CertKey::P256(secret), Spki::EcdsaP256(public)) => {
                p256_public_key(secret).is_ok_and(|own| own == *public)
            }
            (CertKey::Ed25519(seed), Spki::Ed25519(public)) => ed25519_public_key(seed) == *public,
            _ => false,
        }
    }

    fn signature_algorithm(&self) -> Vec<u8> {
        der_tlv(
            TAG_SEQUENCE,
            &match self {
                CertKey::P256(_) => der_oid(&[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]),
                CertKey::Ed25519(_) => der_oid(&[0x2b, 0x65, 0x70]),
            },
        )
    }

    fn public_key_info(&self) -> Result<Vec<u8>, String> {
        let (algorithm, key) = match self {
            CertKey::P256(secret) => {
                (der_p256_key_algorithm(), p256_public_key(secret)?.to_vec())
            }
            CertKey::Ed25519(seed) => {
                (der_oid(&[0x2b, 0x65, 0x70]), ed25519_public_key(seed).to_vec())
            }
        };
        let mut body = der_tlv(TAG_SEQUENCE, &algorithm);
        body.extend_from_slice(&der_octet_bit_string(&key));
        Ok(der_tlv(TAG_SEQUENCE, &body))
    }
}

/// The AlgorithmIdentifier contents for a P-256 key: id-ecPublicKey with prime256v1.
fn der_p256_key_algorithm() -> Vec<u8> {
    let mut algorithm = der_oid(&[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]);
    algorithm.extend_from_slice(&der_oid(&[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]));
    algorithm
}

const OID_P256: &str = "1.2.840.10045.3.1.7";

/// Parses an unencrypted PKCS#8 (`PRIVATE KEY`) or SEC 1 (`EC PRIVATE KEY`) PEM key. The key must
/// be ECDSA P-256 or Ed25519.
pub fn parse_pem_private_key(pem: &str) -> Result<CertKey, String> {
    if ["-----BEGIN ENCRYPTED PRIVATE KEY-----", "Proc-Type: 4,ENCRYPTED"]
        .iter()
        .any(|marker| pem.contains(marker))
    {
        return Err("encrypted PEM private keys are not supported".to_string());
    }
    if let Some(der) = pem_decode(pem, PEM_PKCS8_KEY)?.first() {
        return parse_pkcs8_key(der);
    }
    match pem_decode(pem, PEM_SEC1_KEY)?.first() {
        Some(der) => parse_sec1_key(der, None),
        None => Err("no PEM private key found".to_string()),
    }
}

/// RFC 5958 OneAsymmetricKey, which includes version 1 PrivateKeyInfo.
fn parse_pkcs8_key(der: &[u8]) -> Result<CertKey, String> {
    let mut outer = Der::new(der);
    let mut info = Der::new(outer.expect(TAG_SEQUENCE, "PKCS#8 private key")?.body);
    outer.finish("PKCS#8 private key")?;
    parse_unsigned_integer(&mut info, "PKCS#8 version")?;
    let mut algorithm = Der::new(info.expect(TAG_SEQUENCE, "private key algorithm")?.body);
    let oid = parse_oid(algorithm.expect(TAG_OID, "private key algorithm")?.body)?;
    let key = info.expect(TAG_OCTET_STRING, "private key")?.body;
    match oid.as_str() {
        "1.3.101.112" => {
            let mut inner = Der::new(key);
            let seed = inner.expect(TAG_OCTET_STRING, "Ed25519 private key")?.body;
            inner.finish("Ed25519 private key")?;
            seed.try_into()
                .map(CertKey::Ed25519)
                .map_err(|_| "Ed25519 private key must hold 32 bytes".to_string())
        }
        "1.2.840.10045.2.1" => {
            let curve = parse_oid(algorithm.expect(TAG_OID, "EC named curve")?.body)?;
            parse_sec1_key(key, Some(curve))
        }
        _ => Err(format!("unsupported private key algorithm {oid}")),
    }
}

/// RFC 5915 ECPrivateKey. PKCS#8 names the curve outside this structure.
fn parse_sec1_key(der: &[u8], outer_curve: Option<String>) -> Result<CertKey, String> {
    let mut outer = Der::new(der);
    let mut key = Der::new(outer.expect(TAG_SEQUENCE, "EC private key")?.body);
    outer.finish("EC private key")?;
    if parse_unsigned_integer(&mut key, "EC private key version")? != [1] {
        return Err("unsupported EC private key version".to_string());
    }
    let secret = key.expect(TAG_OCTET_STRING, "EC private key")?.body;
    let inner_curve = match key.optional(0xa0)? {
        Some(params) => {
            let curve = Der::new(params.body).expect(TAG_OID, "EC named curve")?;
            Some(parse_oid(curve.body)?)
        }
        None => None,
    };
    let curves = [&outer_curve, &inner_curve];
    if curves.iter().all(|c| c.is_none()) {
        return Err("EC private key does not name its curve".to_string());
    }
    if let Some(curve) = curves.into_iter().flatten().find(|curve| *curve != OID_P256) {
        return Err(format!("unsupported EC private key curve {curve}"));
    }
    let secret: [u8; 32] = secret
        .try_into()
        .map_err(|_| "P-256 private key must hold 32 bytes".to_string())?;
    let public = p256_public_key(&secret)?;
    if let Some(field) = key.optional(0xa1)?
        && parse_octet_bit_string(&mut Der::new(field.body), "EC public key")? != public
    {
        return Err("EC private key does not match its embedded public key".to_string());
    }
    Ok(CertKey::P256(secret))
}

fn der_pkcs8(algorithm: &[u8], private_key: &[u8]) -> Vec<u8> {
    let fields = [
        der_unsigned_integer(&[0]),
        der_tlv(TAG_SEQUENCE, algorithm),
        der_tlv(TAG_OCTET_STRING, private_key),
    ];
    der_tlv(TAG_SEQUENCE, &fields.concat())
}

/// Encodes a P-256 secret as PKCS#8 PEM. A secret outside `[1, n - 1]` has no public key, and
/// every parser, including [`parse_pem_private_key`], rejects the result.
pub fn pem_encode_pkcs8_p256(secret: &[u8; 32]) -> String {
    let mut fields = der_unsigned_integer(&[1]);
    fields.extend_from_slice(&der_tlv(TAG_OCTET_STRING, secret));
    if let Ok(public) = p256_public_key(secret) {
        fields.extend_from_slice(&der_tlv(0xa1, &der_octet_bit_string(&public)));
    }
    let key = der_tlv(TAG_SEQUENCE, &fields);
    pem_encode(PEM_PKCS8_KEY, &der_pkcs8(&der_p256_key_algorithm(), &key))
}

/// Encodes an Ed25519 seed as PKCS#8 PEM (RFC 8410).
pub fn pem_encode_pkcs8_ed25519(seed: &[u8; 32]) -> String {
    let key = der_tlv(TAG_OCTET_STRING, seed);
    pem_encode(PEM_PKCS8_KEY, &der_pkcs8(&der_oid(&[0x2b, 0x65, 0x70]), &key))
}

/// Contents of a minted certificate. Use the same CN for subject and issuer to self-sign.
#[derive(Debug, Clone)]
pub struct CertSpec {
    pub subject_cn: String,
    pub issuer_cn: String,
    pub serial: u64,
    pub not_before_unix: i64,
    pub not_after_unix: i64,
    pub is_ca: bool,
    pub path_len: Option<u8>,
    pub san_dns: Vec<String>,
    pub san_ips: Vec<IpAddr>,
}

fn der_oid(encoded: &[u8]) -> Vec<u8> {
    der_tlv(TAG_OID, encoded)
}

fn der_octet_bit_string(bytes: &[u8]) -> Vec<u8> {
    let mut body = vec![0u8];
    body.extend_from_slice(bytes);
    der_tlv(TAG_BIT_STRING, &body)
}

/// Attribute types for minted distinguished names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DnAttribute {
    CommonName,
    Country,
    Organization,
    OrganizationalUnit,
}

/// A distinguished name with one attribute per RDN, most significant first.
pub type DistinguishedName = Vec<(DnAttribute, String)>;

/// Optional contents of a minted certificate beyond [`CertSpec`]. The default adds nothing.
#[derive(Debug, Clone, Default)]
pub struct CertSpecExt {
    /// Replaces the CN-only subject.
    pub subject_dn: Option<DistinguishedName>,
    /// Replaces the CN-only issuer. It must equal the issuer certificate's subject.
    pub issuer_dn: Option<DistinguishedName>,
    pub permitted_directory_names: Vec<DistinguishedName>,
    pub excluded_directory_names: Vec<DistinguishedName>,
    pub aia_ocsp_urls: Vec<String>,
    pub crl_dp_urls: Vec<String>,
    /// Replaces the default purpose, which is server authentication for leaves and none for CAs.
    pub ext_key_usage: Option<ExtKeyUsage>,
    /// Replaces the first keyUsage octet, where bit 7 is digitalSignature.
    pub key_usage: Option<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtKeyUsage {
    ServerAuth,
    ClientAuth,
    OcspSigning,
}

fn der_dn(dn: &[(DnAttribute, String)]) -> Vec<u8> {
    let rdns: Vec<u8> = dn
        .iter()
        .flat_map(|(attribute, value)| {
            let (arc, tag) = match attribute {
                DnAttribute::CommonName => (3, TAG_UTF8_STRING),
                DnAttribute::Country => (6, TAG_PRINTABLE_STRING),
                DnAttribute::Organization => (10, TAG_UTF8_STRING),
                DnAttribute::OrganizationalUnit => (11, TAG_UTF8_STRING),
            };
            let mut atv = der_oid(&[0x55, 0x04, arc]);
            atv.extend_from_slice(&der_tlv(tag, value.as_bytes()));
            der_tlv(TAG_SET, &der_tlv(TAG_SEQUENCE, &atv))
        })
        .collect();
    der_tlv(TAG_SEQUENCE, &rdns)
}

fn der_common_name(cn: &str) -> Vec<u8> {
    der_dn(&[(DnAttribute::CommonName, cn.to_string())])
}

/// RFC 5280 §4.1.2.5: UTCTime through 2049, then GeneralizedTime.
fn der_time(unix: i64) -> Vec<u8> {
    let digits: String = format_unix_time(unix)
        .chars()
        .filter(char::is_ascii_digit)
        .collect();
    if ("1950".."2050").contains(&&digits[..4]) {
        der_tlv(TAG_UTC_TIME, format!("{}Z", &digits[2..]).as_bytes())
    } else {
        der_tlv(TAG_GENERALIZED_TIME, format!("{digits}Z").as_bytes())
    }
}

/// An extension under the `2.5.29` arc.
fn der_extension(arc: u8, critical: bool, value: &[u8]) -> Vec<u8> {
    der_extension_with_oid(&[0x55, 0x1d, arc], critical, value)
}

fn der_extension_with_oid(oid: &[u8], critical: bool, value: &[u8]) -> Vec<u8> {
    let mut body = der_oid(oid);
    if critical {
        body.extend_from_slice(&der_tlv(TAG_BOOLEAN, &[0xff]));
    }
    body.extend_from_slice(&der_tlv(TAG_OCTET_STRING, value));
    der_tlv(TAG_SEQUENCE, &body)
}

fn der_directory_subtrees(tag: u8, names: &[DistinguishedName]) -> Vec<u8> {
    if names.is_empty() {
        return Vec::new();
    }
    let subtrees: Vec<u8> = names
        .iter()
        .flat_map(|dn| der_tlv(TAG_SEQUENCE, &der_tlv(GENERAL_NAME_DIRECTORY, &der_dn(dn))))
        .collect();
    der_tlv(tag, &subtrees)
}

/// Extensions that exist only when [`CertSpecExt`] asks for them.
fn der_optional_extensions(ext: &CertSpecExt) -> Vec<u8> {
    let mut list = Vec::new();
    let subtrees = [
        der_directory_subtrees(0xa0, &ext.permitted_directory_names),
        der_directory_subtrees(0xa1, &ext.excluded_directory_names),
    ]
    .concat();
    if !subtrees.is_empty() {
        list.extend_from_slice(&der_extension(30, true, &der_tlv(TAG_SEQUENCE, &subtrees)));
    }
    if !ext.crl_dp_urls.is_empty() {
        let points: Vec<u8> = ext
            .crl_dp_urls
            .iter()
            .flat_map(|url| {
                let full_name = der_tlv(0xa0, &der_tlv(GENERAL_NAME_URI, url.as_bytes()));
                der_tlv(TAG_SEQUENCE, &der_tlv(0xa0, &full_name))
            })
            .collect();
        list.extend_from_slice(&der_extension(31, false, &der_tlv(TAG_SEQUENCE, &points)));
    }
    if !ext.aia_ocsp_urls.is_empty() {
        let descriptions: Vec<u8> = ext
            .aia_ocsp_urls
            .iter()
            .flat_map(|url| {
                let mut access = der_oid(&[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x01]);
                access.extend_from_slice(&der_tlv(GENERAL_NAME_URI, url.as_bytes()));
                der_tlv(TAG_SEQUENCE, &access)
            })
            .collect();
        list.extend_from_slice(&der_extension_with_oid(
            &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x01, 0x01],
            false,
            &der_tlv(TAG_SEQUENCE, &descriptions),
        ));
    }
    list
}

fn der_extensions(spec: &CertSpec, ext: &CertSpecExt) -> Vec<u8> {
    let mut list = Vec::new();
    let mut basic = Vec::new();
    if spec.is_ca {
        basic = der_tlv(TAG_BOOLEAN, &[0xff]);
        if let Some(len) = spec.path_len {
            basic.extend_from_slice(&der_unsigned_integer(&[len]));
        }
    }
    list.extend_from_slice(&der_extension(19, true, &der_tlv(TAG_SEQUENCE, &basic)));
    let key_usage = ext.key_usage.unwrap_or(if spec.is_ca {
        KEY_USAGE_KEY_CERT_SIGN | KEY_USAGE_CRL_SIGN
    } else {
        KEY_USAGE_DIGITAL_SIGNATURE
    });
    let key_usage = [key_usage.trailing_zeros().min(7) as u8, key_usage];
    list.extend_from_slice(&der_extension(15, true, &der_tlv(TAG_BIT_STRING, &key_usage)));
    let default_purpose = (!spec.is_ca).then_some(ExtKeyUsage::ServerAuth);
    if let Some(purpose) = ext.ext_key_usage.or(default_purpose) {
        let arc = match purpose {
            ExtKeyUsage::ServerAuth => 1,
            ExtKeyUsage::ClientAuth => 2,
            ExtKeyUsage::OcspSigning => 9,
        };
        let oid = der_oid(&[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, arc]);
        list.extend_from_slice(&der_extension(37, false, &der_tlv(TAG_SEQUENCE, &oid)));
    }
    let dns = spec
        .san_dns
        .iter()
        .map(|name| der_tlv(GENERAL_NAME_DNS, name.as_bytes()));
    let ips = spec
        .san_ips
        .iter()
        .map(|ip| der_tlv(GENERAL_NAME_IP, &ip_octets(ip)));
    let names: Vec<u8> = dns.chain(ips).flatten().collect();
    if !names.is_empty() {
        list.extend_from_slice(&der_extension(17, false, &der_tlv(TAG_SEQUENCE, &names)));
    }
    list.extend_from_slice(&der_optional_extensions(ext));
    der_tlv(0xa3, &der_tlv(TAG_SEQUENCE, &list))
}

/// Mints a DER X.509 v3 certificate for `subject_key`, signed by `issuer_key`.
/// The same inputs always produce the same bytes.
pub fn mint_x509_v3(
    spec: &CertSpec,
    subject_key: &CertKey,
    issuer_key: &CertKey,
) -> Result<Vec<u8>, String> {
    mint_x509_v3_ext(spec, &CertSpecExt::default(), subject_key, issuer_key)
}

/// Mints a certificate like [`mint_x509_v3`], with the additional contents in `ext`.
pub fn mint_x509_v3_ext(
    spec: &CertSpec,
    ext: &CertSpecExt,
    subject_key: &CertKey,
    issuer_key: &CertKey,
) -> Result<Vec<u8>, String> {
    let name = |dn: &Option<DistinguishedName>, cn: &str| match dn {
        Some(dn) => der_dn(dn),
        None => der_common_name(cn),
    };
    let algorithm = issuer_key.signature_algorithm();
    let mut validity = der_time(spec.not_before_unix);
    validity.extend_from_slice(&der_time(spec.not_after_unix));
    let tbs_fields = [
        der_tlv(0xa0, &der_unsigned_integer(&[2])),
        der_unsigned_integer(&spec.serial.to_be_bytes()),
        algorithm.clone(),
        name(&ext.issuer_dn, &spec.issuer_cn),
        der_tlv(TAG_SEQUENCE, &validity),
        name(&ext.subject_dn, &spec.subject_cn),
        subject_key.public_key_info()?,
        der_extensions(spec, ext),
    ];
    let tbs = der_tlv(TAG_SEQUENCE, &tbs_fields.concat());
    let signature = der_octet_bit_string(&issuer_key.sign(&tbs)?);
    Ok(der_tlv(TAG_SEQUENCE, &[tbs, algorithm, signature].concat()))
}

pub fn mint_x509_v3_p256(
    spec: &CertSpec,
    subject_secret: &[u8; 32],
    issuer_secret: &[u8; 32],
) -> Result<Vec<u8>, String> {
    mint_x509_v3(
        spec,
        &CertKey::P256(*subject_secret),
        &CertKey::P256(*issuer_secret),
    )
}

pub fn mint_x509_v3_ed25519(
    spec: &CertSpec,
    subject_seed: &[u8; 32],
    issuer_seed: &[u8; 32],
) -> Result<Vec<u8>, String> {
    mint_x509_v3(
        spec,
        &CertKey::Ed25519(*subject_seed),
        &CertKey::Ed25519(*issuer_seed),
    )
}

// ============================================================================
// Certificate Revocation: RFC 5280 CRLs + RFC 6960 OCSP
// ============================================================================

/// FIPS 180-4 SHA-1. RFC 6960 responders identify issuers by SHA-1 hashes, and this is its only
/// use. Signatures over SHA-1 are never accepted.
fn sha1_for_cert_id(input: &[u8]) -> [u8; 20] {
    let mut message = input.to_vec();
    message.push(0x80);
    message.resize(message.len().next_multiple_of(64), 0);
    if message.len() - input.len() < 9 {
        message.resize(message.len() + 64, 0);
    }
    let length_at = message.len() - 8;
    message[length_at..].copy_from_slice(&(input.len() as u64 * 8).to_be_bytes());

    let mut h = [0x6745_2301u32, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476, 0xc3d2_e1f0];
    for block in message.chunks_exact(64) {
        let mut w = [0u32; 80];
        for (word, bytes) in w.iter_mut().zip(block.chunks_exact(4)) {
            *word = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let [mut a, mut b, mut c, mut d, mut e] = h;
        for (i, word) in w.iter().enumerate() {
            let (f, k) = match i {
                0..20 => ((b & c) | (!b & d), 0x5a82_7999),
                20..40 => (b ^ c ^ d, 0x6ed9_eba1),
                40..60 => ((b & c) | (b & d) | (c & d), 0x8f1b_bcdc),
                _ => (b ^ c ^ d, 0xca62_c1d6u32),
            };
            let next = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(*word);
            (e, d, c, b, a) = (d, c, b.rotate_left(30), a, next);
        }
        for (state, value) in h.iter_mut().zip([a, b, c, d, e]) {
            *state = state.wrapping_add(value);
        }
    }
    let mut out = [0u8; 20];
    for (bytes, word) in out.chunks_exact_mut(4).zip(h) {
        bytes.copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// An authenticated answer about one certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
enum RevocationStatus {
    Good,
    Revoked(RevocationDetails),
    /// The OCSP responder does not know the certificate.
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct RevocationDetails {
    revoked_at_unix: i64,
    /// RFC 5280 §5.3.1 CRLReason.
    reason: Option<u8>,
}

impl RevocationDetails {
    fn describe(&self) -> String {
        let reason = match self.reason {
            None | Some(0) => "unspecified",
            Some(1) => "keyCompromise",
            Some(2) => "cACompromise",
            Some(3) => "affiliationChanged",
            Some(4) => "superseded",
            Some(5) => "cessationOfOperation",
            Some(6) => "certificateHold",
            Some(8) => "removeFromCRL",
            Some(9) => "privilegeWithdrawn",
            Some(10) => "aACompromise",
            Some(_) => "unknown reason",
        };
        format!("{reason} at {}", format_unix_time(self.revoked_at_unix))
    }
}

fn parse_reason(der: &mut Der) -> Result<u8, String> {
    match der.expect(TAG_ENUMERATED, "revocation reason")?.body {
        [reason] => Ok(*reason),
        _ => Err("invalid revocation reason".to_string()),
    }
}

/// Rejects structures with a critical extension that is not in `handled`.
fn check_critical(extensions: &[Extension], handled: &[&str], what: &str) -> Result<(), String> {
    match extensions
        .iter()
        .find(|ext| ext.critical && !handled.contains(&ext.oid.as_str()))
    {
        Some(ext) => Err(format!("{what} has unsupported critical extension {}", ext.oid)),
        None => Ok(()),
    }
}

/// Which certificates a CRL covers (RFC 5280 §5.2.5 issuingDistributionPoint).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct CrlScope {
    /// When not empty, the CRL covers only certificates that name one of these locations.
    distribution_points: Vec<String>,
    only_user_certs: bool,
    only_ca_certs: bool,
}

impl CrlScope {
    fn parse(value: &[u8]) -> Result<Self, String> {
        let seq = Der::new(value).expect(TAG_SEQUENCE, "issuingDistributionPoint")?;
        let mut fields = Der::new(seq.body);
        let mut scope = Self::default();
        if let Some(name) = fields.optional(0xa0)? {
            scope.distribution_points = parse_distribution_point_uris(name.body)?;
            if scope.distribution_points.is_empty() {
                return Err("CRL distribution point has no URI".to_string());
            }
        }
        while !fields.is_empty() {
            let field = fields.next()?;
            match field.tag {
                0x81 => scope.only_user_certs = parse_boolean(field.body)?,
                0x82 => scope.only_ca_certs = parse_boolean(field.body)?,
                _ => {
                    return Err(
                        "partial-reason, indirect, and attribute CRLs are not supported".to_string()
                    );
                }
            }
        }
        Ok(scope)
    }

    fn covers(&self, cert: &X509Cert) -> bool {
        let named = self.distribution_points.is_empty()
            || self.distribution_points.iter().any(|url| cert.crl_urls.contains(url));
        named && !(self.only_user_certs && cert.is_ca) && !(self.only_ca_certs && !cert.is_ca)
    }
}

/// A parsed RFC 5280 CertificateList. Call [`X509Crl::verify`] before trusting its contents.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X509Crl {
    tbs_raw: Vec<u8>,
    sig_alg: SigAlg,
    signature: Vec<u8>,
    issuer_dn: Vec<Rdn>,
    pub this_update_unix: i64,
    pub next_update_unix: Option<i64>,
    /// Serial numbers without leading zero bytes.
    revoked: Vec<(Vec<u8>, RevocationDetails)>,
    scope: CrlScope,
}

impl X509Crl {
    /// Parses a complete v1 or v2 CRL. Delta and indirect CRLs are rejected.
    pub fn parse(der: &[u8]) -> Result<Self, String> {
        let mut outer = Der::new(der);
        let mut list = Der::new(outer.expect(TAG_SEQUENCE, "CRL")?.body);
        outer.finish("CRL")?;
        let tbs = list.expect(TAG_SEQUENCE, "TBSCertList")?;
        let algorithm = list.expect(TAG_SEQUENCE, "CRL signatureAlgorithm")?;
        let signature = parse_octet_bit_string(&mut list, "CRL signatureValue")?;
        list.finish("CRL")?;

        let mut fields = Der::new(tbs.body);
        fields.optional(TAG_INTEGER)?; // version
        if fields.expect(TAG_SEQUENCE, "TBSCertList signature")?.raw != algorithm.raw {
            return Err("CRL signature algorithms disagree".to_string());
        }
        let issuer = fields.expect(TAG_SEQUENCE, "CRL issuer")?;
        let this_update_unix = parse_time(&fields.next()?)?;
        let next_update_unix = match fields.rest.first() {
            Some(&(TAG_UTC_TIME | TAG_GENERALIZED_TIME)) => Some(parse_time(&fields.next()?)?),
            _ => None,
        };
        let mut revoked = Vec::new();
        if let Some(entries) = fields.optional(TAG_SEQUENCE)? {
            let mut entries = Der::new(entries.body);
            while !entries.is_empty() {
                let entry = entries.expect(TAG_SEQUENCE, "revoked certificate")?;
                revoked.push(Self::parse_entry(entry.body)?);
            }
        }
        let mut scope = CrlScope::default();
        if let Some(wrapper) = fields.optional(0xa0)? {
            let list = Der::new(wrapper.body).expect(TAG_SEQUENCE, "CRL extensions")?;
            let extensions = parse_extension_list(list.body)?;
            check_critical(&extensions, &[OID_ISSUING_DISTRIBUTION_POINT], "CRL")?;
            for ext in &extensions {
                match ext.oid.as_str() {
                    OID_ISSUING_DISTRIBUTION_POINT => scope = CrlScope::parse(ext.value)?,
                    OID_DELTA_CRL_INDICATOR => {
                        return Err("delta CRLs are not supported".to_string());
                    }
                    _ => {}
                }
            }
        }
        fields.finish("TBSCertList")?;
        Ok(Self {
            tbs_raw: tbs.raw.to_vec(),
            sig_alg: parse_sig_alg(algorithm.body)?,
            signature: signature.to_vec(),
            issuer_dn: parse_dn(issuer.body)?,
            this_update_unix,
            next_update_unix,
            revoked,
            scope,
        })
    }

    fn parse_entry(body: &[u8]) -> Result<(Vec<u8>, RevocationDetails), String> {
        let mut entry = Der::new(body);
        let serial = entry.expect(TAG_INTEGER, "revoked serial number")?.body;
        let revoked_at_unix = parse_time(&entry.next()?)?;
        let mut reason = None;
        if let Some(list) = entry.optional(TAG_SEQUENCE)? {
            let extensions = parse_extension_list(list.body)?;
            check_critical(&extensions, &[OID_CRL_REASON], "CRL entry")?;
            if let Some(ext) = extensions.iter().find(|ext| ext.oid == OID_CRL_REASON) {
                reason = Some(parse_reason(&mut Der::new(ext.value))?);
            }
        }
        entry.finish("revoked certificate")?;
        let details = RevocationDetails {
            revoked_at_unix,
            reason,
        };
        Ok((serial_magnitude(serial), details))
    }

    /// Checks that `issuer` signed this CRL, may sign CRLs, and that the CRL is current.
    pub fn verify(&self, issuer: &X509Cert, now_unix: i64) -> Result<(), String> {
        let label = issuer.label();
        if self.issuer_dn != issuer.subject_dn {
            return Err(format!("CRL was not issued by '{label}'"));
        }
        if !issuer.allows_key_usage(KEY_USAGE_CRL_SIGN) {
            return Err(format!("CA '{label}' key usage does not permit signing CRLs"));
        }
        issuer
            .spki
            .verify(&self.sig_alg, &self.tbs_raw, &self.signature)
            .map_err(|e| format!("CRL issued by '{label}': {e}"))?;
        check_freshness("CRL", self.this_update_unix, self.next_update_unix, now_unix, 0)
    }

    fn status_of(&self, cert: &X509Cert) -> Result<RevocationStatus, String> {
        if !self.scope.covers(cert) {
            return Err(format!("CRL does not cover certificate '{}'", cert.label()));
        }
        let entry = self.revoked.iter().find(|(serial, _)| *serial == cert.serial);
        Ok(match entry {
            Some((_, details)) => RevocationStatus::Revoked(details.clone()),
            None => RevocationStatus::Good,
        })
    }
}

const OID_CRL_REASON: &str = "2.5.29.21";
const OID_DELTA_CRL_INDICATOR: &str = "2.5.29.27";
const OID_ISSUING_DISTRIBUTION_POINT: &str = "2.5.29.28";
const OID_OCSP_BASIC: &str = "1.3.6.1.5.5.7.48.1.1";

/// Clock difference tolerated between this machine and an OCSP responder.
const OCSP_CLOCK_SKEW_SECS: i64 = 300;

fn check_freshness(
    what: &str,
    this_update: i64,
    next_update: Option<i64>,
    now: i64,
    skew: i64,
) -> Result<(), String> {
    if this_update > now + skew {
        return Err(format!("{what} is not valid before {}", format_unix_time(this_update)));
    }
    match next_update {
        Some(next) if next < now - skew => {
            Err(format!("{what} is stale since {}", format_unix_time(next)))
        }
        _ => Ok(()),
    }
}

/// The hash an OCSP CertID uses for the issuer's name and key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CertIdHash {
    Sha1,
    Sha256,
}

impl CertIdHash {
    fn from_oid(oid: &str) -> Option<Self> {
        match oid {
            "1.3.14.3.2.26" => Some(CertIdHash::Sha1),
            "2.16.840.1.101.3.4.2.1" => Some(CertIdHash::Sha256),
            _ => None,
        }
    }

    fn digest(self, bytes: &[u8]) -> Vec<u8> {
        match self {
            CertIdHash::Sha1 => sha1_for_cert_id(bytes).to_vec(),
            CertIdHash::Sha256 => sha256_bytes(bytes).to_vec(),
        }
    }

    /// RFC 6960 §4.1.1 CertID for `cert` as issued by `issuer`.
    fn der_cert_id(self, cert: &X509Cert, issuer: &X509Cert) -> Vec<u8> {
        let oid: &[u8] = match self {
            CertIdHash::Sha1 => &[0x2b, 0x0e, 0x03, 0x02, 0x1a],
            CertIdHash::Sha256 => &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01],
        };
        let algorithm = [der_oid(oid), der_tlv(TAG_NULL, &[])].concat();
        let fields = [
            der_tlv(TAG_SEQUENCE, &algorithm),
            der_tlv(TAG_OCTET_STRING, &self.digest(&cert.issuer_raw)),
            der_tlv(TAG_OCTET_STRING, &self.digest(&issuer.public_key_bits)),
            der_unsigned_integer(&cert.serial),
        ];
        der_tlv(TAG_SEQUENCE, &fields.concat())
    }
}

/// Whether a response's CertID names `cert` as issued by `issuer`.
fn cert_id_matches(body: &[u8], cert: &X509Cert, issuer: &X509Cert) -> Result<bool, String> {
    let mut fields = Der::new(body);
    let algorithm = fields.expect(TAG_SEQUENCE, "CertID hash algorithm")?;
    let oid = Der::new(algorithm.body).expect(TAG_OID, "CertID hash algorithm")?;
    let name_hash = fields.expect(TAG_OCTET_STRING, "issuerNameHash")?.body;
    let key_hash = fields.expect(TAG_OCTET_STRING, "issuerKeyHash")?.body;
    let serial = fields.expect(TAG_INTEGER, "CertID serialNumber")?.body;
    fields.finish("CertID")?;
    Ok(CertIdHash::from_oid(&parse_oid(oid.body)?).is_some_and(|hash| {
        serial_magnitude(serial) == cert.serial
            && name_hash == hash.digest(&cert.issuer_raw)
            && key_hash == hash.digest(&issuer.public_key_bits)
    }))
}

/// Builds a DER OCSPRequest for one certificate. It holds a SHA-1 CertID and no nonce, as
/// RFC 5019 requires, because public responders serve pre-signed responses.
pub fn build_ocsp_request(leaf_der: &[u8], issuer_der: &[u8]) -> Result<Vec<u8>, String> {
    let (leaf, issuer) = (X509Cert::parse(leaf_der)?, X509Cert::parse(issuer_der)?);
    Ok(ocsp_request(&leaf, &issuer))
}

fn ocsp_request(leaf: &X509Cert, issuer: &X509Cert) -> Vec<u8> {
    let request = der_tlv(TAG_SEQUENCE, &CertIdHash::Sha1.der_cert_id(leaf, issuer));
    let request_list = der_tlv(TAG_SEQUENCE, &request);
    der_tlv(TAG_SEQUENCE, &der_tlv(TAG_SEQUENCE, &request_list))
}

/// Verifies an OCSPResponse and returns the status of `leaf`. Fails when the response is
/// unsuccessful, unauthenticated, out of date, or about another certificate.
fn ocsp_status(
    response_der: &[u8],
    leaf: &X509Cert,
    issuer: &X509Cert,
    now_unix: i64,
) -> Result<RevocationStatus, String> {
    let mut outer = Der::new(response_der);
    let mut response = Der::new(outer.expect(TAG_SEQUENCE, "OCSPResponse")?.body);
    outer.finish("OCSPResponse")?;
    match response.expect(TAG_ENUMERATED, "OCSP responseStatus")?.body {
        [0] => {}
        [1] => return Err("OCSP responder: malformedRequest".to_string()),
        [2] => return Err("OCSP responder: internalError".to_string()),
        [3] => return Err("OCSP responder: tryLater".to_string()),
        [5] => return Err("OCSP responder: sigRequired".to_string()),
        [6] => return Err("OCSP responder: unauthorized".to_string()),
        _ => return Err("OCSP responder: invalid response status".to_string()),
    }
    let wrapper = response.expect(0xa0, "OCSP responseBytes")?;
    let mut bytes = Der::new(Der::new(wrapper.body).expect(TAG_SEQUENCE, "OCSP responseBytes")?.body);
    let response_type = parse_oid(bytes.expect(TAG_OID, "OCSP responseType")?.body)?;
    if response_type != OID_OCSP_BASIC {
        return Err(format!("unsupported OCSP response type {response_type}"));
    }
    let basic_der = bytes.expect(TAG_OCTET_STRING, "OCSP response")?.body;

    let mut outer = Der::new(basic_der);
    let mut basic = Der::new(outer.expect(TAG_SEQUENCE, "BasicOCSPResponse")?.body);
    outer.finish("BasicOCSPResponse")?;
    let tbs = basic.expect(TAG_SEQUENCE, "OCSP tbsResponseData")?;
    let algorithm = parse_sig_alg(basic.expect(TAG_SEQUENCE, "OCSP signatureAlgorithm")?.body)?;
    let signature = parse_octet_bit_string(&mut basic, "OCSP signature")?;
    let mut responder_certs = Vec::new();
    if let Some(wrapper) = basic.optional(0xa0)? {
        let mut certs = Der::new(Der::new(wrapper.body).expect(TAG_SEQUENCE, "OCSP certs")?.body);
        while !certs.is_empty() && responder_certs.len() < MAX_CHAIN_CERTS {
            responder_certs.push(certs.expect(TAG_SEQUENCE, "OCSP responder certificate")?.raw);
        }
    }
    check_ocsp_signature(tbs.raw, &algorithm, signature, &responder_certs, issuer, now_unix)?;

    let mut data = Der::new(tbs.body);
    data.optional(0xa0)?; // version
    data.next()?; // responderID: the signature check already identified the responder
    data.expect(TAG_GENERALIZED_TIME, "OCSP producedAt")?;
    let mut singles = Der::new(data.expect(TAG_SEQUENCE, "OCSP responses")?.body);
    if let Some(wrapper) = data.optional(0xa1)? {
        let list = Der::new(wrapper.body).expect(TAG_SEQUENCE, "OCSP extensions")?;
        check_critical(&parse_extension_list(list.body)?, &[], "OCSP response")?;
    }
    while !singles.is_empty() {
        let mut single = Der::new(singles.expect(TAG_SEQUENCE, "OCSP SingleResponse")?.body);
        let cert_id = single.expect(TAG_SEQUENCE, "OCSP CertID")?;
        if cert_id_matches(cert_id.body, leaf, issuer)? {
            return parse_single_response(&mut single, now_unix);
        }
    }
    Err(format!("OCSP response does not cover certificate '{}'", leaf.label()))
}

/// Accepts the certificate's issuer, or a responder that the issuer delegated to
/// (RFC 6960 §4.2.2.2).
fn check_ocsp_signature(
    tbs_raw: &[u8],
    algorithm: &SigAlg,
    signature: &[u8],
    responder_certs: &[&[u8]],
    issuer: &X509Cert,
    now_unix: i64,
) -> Result<(), String> {
    let by_issuer = issuer.spki.verify(algorithm, tbs_raw, signature);
    if by_issuer.is_ok() {
        return Ok(());
    }
    let by_delegate = |der: &&[u8]| -> Result<(), String> {
        let responder = X509Cert::parse(der)?;
        let may_sign_ocsp = responder
            .ext_key_usage
            .as_ref()
            .is_some_and(|list| list.iter().any(|oid| oid == OID_EKU_OCSP_SIGNING));
        if !may_sign_ocsp || !responder.allows_key_usage(KEY_USAGE_DIGITAL_SIGNATURE) {
            return Err(format!("'{}' is not an OCSP signing certificate", responder.label()));
        }
        responder.check_critical_extensions()?;
        responder.check_validity(now_unix)?;
        responder.check_issued_by(issuer)?;
        responder.spki.verify(algorithm, tbs_raw, signature)
    };
    let mut error = by_issuer;
    for der in responder_certs {
        error = by_delegate(der);
        if error.is_ok() {
            return Ok(());
        }
    }
    error.map_err(|e| format!("OCSP response is not signed by an authorized responder: {e}"))
}

/// Reads the fields of a SingleResponse that follow its CertID.
fn parse_single_response(single: &mut Der, now_unix: i64) -> Result<RevocationStatus, String> {
    let status = single.next()?;
    let this_update = parse_time(&single.next()?)?;
    let next_update = match single.optional(0xa0)? {
        Some(field) => Some(parse_time(&Der::new(field.body).next()?)?),
        None => None,
    };
    if let Some(wrapper) = single.optional(0xa1)? {
        let list = Der::new(wrapper.body).expect(TAG_SEQUENCE, "OCSP extensions")?;
        check_critical(&parse_extension_list(list.body)?, &[], "OCSP response")?;
    }
    single.finish("OCSP SingleResponse")?;
    let skew = OCSP_CLOCK_SKEW_SECS;
    check_freshness("OCSP response", this_update, next_update, now_unix, skew)?;
    match status.tag {
        0x80 => Ok(RevocationStatus::Good),
        0xa1 => {
            let mut info = Der::new(status.body);
            Ok(RevocationStatus::Revoked(RevocationDetails {
                revoked_at_unix: parse_time(&info.next()?)?,
                reason: match info.optional(0xa0)? {
                    Some(field) => Some(parse_reason(&mut Der::new(field.body))?),
                    None => None,
                },
            }))
        }
        0x82 => Ok(RevocationStatus::Unknown),
        other => Err(format!("invalid OCSP certificate status tag 0x{other:02x}")),
    }
}

/// Unverified revocation data in DER.
enum RevocationEvidence {
    Ocsp(Vec<u8>),
    Crl(Vec<u8>),
}

impl RevocationEvidence {
    /// Tells the two formats apart by their first field, because servers mislabel content types.
    fn detect(body: Vec<u8>) -> Result<Self, String> {
        if let Ok(text) = std::str::from_utf8(&body)
            && let Some(der) = pem_decode(text, PEM_CRL)?.into_iter().next()
        {
            return Ok(RevocationEvidence::Crl(der));
        }
        let first_field = Der::new(&body)
            .expect(TAG_SEQUENCE, "revocation data")
            .and_then(|outer| Der::new(outer.body).next())
            .map(|field| field.tag);
        match first_field {
            Ok(TAG_ENUMERATED) => Ok(RevocationEvidence::Ocsp(body)),
            Ok(TAG_SEQUENCE) => Ok(RevocationEvidence::Crl(body)),
            _ => Err("server returned neither an OCSP response nor a CRL".to_string()),
        }
    }

    fn method(&self) -> &'static str {
        match self {
            RevocationEvidence::Ocsp(_) => "ocsp",
            RevocationEvidence::Crl(_) => "crl",
        }
    }

    fn status(
        &self,
        leaf: &X509Cert,
        issuer: &X509Cert,
        now_unix: i64,
    ) -> Result<RevocationStatus, String> {
        match self {
            RevocationEvidence::Ocsp(der) => ocsp_status(der, leaf, issuer, now_unix),
            RevocationEvidence::Crl(der) => {
                let crl = X509Crl::parse(der)?;
                crl.verify(issuer, now_unix)?;
                crl.status_of(leaf)
            }
        }
    }
}

fn fetch_evidence(url: &str, post: Option<(&str, &[u8])>) -> Result<RevocationEvidence, String> {
    let (status, body) = http_exchange(url, post)?;
    if status != 200 {
        return Err(format!("{url} returned HTTP status {status}"));
    }
    RevocationEvidence::detect(body).map_err(|e| format!("{url}: {e}"))
}

fn fetch_by_ocsp(
    url: &str,
    leaf: &X509Cert,
    issuer: &X509Cert,
) -> Result<RevocationEvidence, String> {
    let request = ocsp_request(leaf, issuer);
    fetch_evidence(url, Some(("application/ocsp-request", &request)))
}

/// Fetches a `.crl` URL with GET. Any other URL is asked by OCSP first, then with GET.
fn fetch_from_url(
    url: &str,
    leaf: &X509Cert,
    issuer: &X509Cert,
) -> Result<RevocationEvidence, String> {
    let path = url.split(['?', '#']).next().unwrap_or(url);
    if path.to_ascii_lowercase().ends_with(".crl") {
        return fetch_evidence(url, None);
    }
    fetch_by_ocsp(url, leaf, issuer).or_else(|ocsp_error| {
        fetch_evidence(url, None).map_err(|crl_error| format!("{ocsp_error}; {crl_error}"))
    })
}

type RevocationAnswer = (&'static str, RevocationStatus);

/// Asks the leaf's own OCSP responders, then its CRL locations. The first authenticated answer
/// is final. Locations without one are skipped.
fn check_leaf_locations(
    leaf: &X509Cert,
    issuer: &X509Cert,
    now_unix: i64,
) -> Result<RevocationAnswer, String> {
    let is_http = |url: &&String| url.starts_with("http://");
    let ocsp = leaf.ocsp_urls.iter().filter(is_http).map(|url| (url, true));
    let crl = leaf.crl_urls.iter().filter(is_http).map(|url| (url, false));
    let mut errors = Vec::new();
    for (url, by_ocsp) in ocsp.chain(crl) {
        let evidence = if by_ocsp {
            fetch_by_ocsp(url, leaf, issuer)
        } else {
            fetch_evidence(url, None)
        };
        let answer = evidence.and_then(|found| {
            let status = found.status(leaf, issuer, now_unix)?;
            Ok((found.method(), status))
        });
        match answer {
            Ok(answer) => return Ok(answer),
            Err(e) => errors.push(e),
        }
    }
    if errors.is_empty() {
        return Err(format!(
            "certificate '{}' names no http:// OCSP responder or CRL",
            leaf.label()
        ));
    }
    Err(format!("revocation status is unavailable: {}", errors.join("; ")))
}

/// Checks whether the first certificate in `leaf_pem` was revoked by the issuer in `issuer_pem`.
///
/// `source` selects the evidence:
/// - an inline `X509 CRL` PEM block
/// - `ocsp:http://...` for an OCSP responder
/// - `http://...` for a CRL when the path ends in `.crl`, otherwise for an OCSP responder with a
///   CRL download as the fallback
/// - blank for the OCSP and CRL locations named in the leaf certificate
///
/// Returns JSON only for a verified `good` status. Revoked, unknown, stale, unauthenticated, and
/// unreachable all return an error. The caller must already trust the issuer certificate.
pub fn check_revocation_json(
    leaf_pem: &str,
    issuer_pem: &str,
    source: &str,
) -> Result<String, String> {
    check_revocation_at(leaf_pem, issuer_pem, source, unix_now())
}

fn check_revocation_at(
    leaf_pem: &str,
    issuer_pem: &str,
    source: &str,
    now_unix: i64,
) -> Result<String, String> {
    let first_cert = |pem: &str| X509Cert::parse(&parse_pem_certs(pem)?[0]);
    let (leaf, issuer) = (first_cert(leaf_pem)?, first_cert(issuer_pem)?);
    // Checked before any request, so an unauthenticated leaf cannot choose where we connect.
    leaf.check_issued_by(&issuer)?;

    let source = source.trim();
    let (method, status) = if source.is_empty() {
        check_leaf_locations(&leaf, &issuer, now_unix)?
    } else {
        let evidence = if let Some(der) = pem_decode(source, PEM_CRL)?.into_iter().next() {
            RevocationEvidence::Crl(der)
        } else if let Some(url) = source.strip_prefix("ocsp:") {
            fetch_by_ocsp(url, &leaf, &issuer)?
        } else if source.starts_with("http://") {
            fetch_from_url(source, &leaf, &issuer)?
        } else {
            return Err("revocation source must be a PEM CRL, an http:// URL, or blank".to_string());
        };
        (evidence.method(), evidence.status(&leaf, &issuer, now_unix)?)
    };

    let serial_hex = match hex_encode(&leaf.serial) {
        hex if hex.is_empty() => "00".to_string(),
        hex => hex,
    };
    match status {
        RevocationStatus::Good => Ok(format_json(&JsonValue::obj(vec![
            ("status", JsonValue::String("good".to_string())),
            ("method", JsonValue::String(method.to_string())),
            ("serialHex", JsonValue::String(serial_hex)),
            ("checkedAtUnix", JsonValue::Int(now_unix)),
        ]))),
        RevocationStatus::Revoked(details) => Err(format!(
            "certificate revoked ({method}: serial {serial_hex}, {})",
            details.describe()
        )),
        RevocationStatus::Unknown => Err(format!(
            "certificate status unknown ({method}: serial {serial_hex})"
        )),
    }
}

// ============================================================================
// Deterministic CRL + OCSP Response Minters
// ============================================================================

/// Contents of a minted CRL.
#[derive(Debug, Clone)]
pub struct CrlSpec {
    pub this_update_unix: i64,
    pub next_update_unix: Option<i64>,
    /// `(serial, revocation time)` pairs.
    pub revoked: Vec<(u64, i64)>,
}

/// Mints a DER X.509 v2 CRL named and signed for the CA certificate `issuer_der`.
pub fn mint_x509_crl_p256(
    issuer_der: &[u8],
    issuer_secret: &[u8; 32],
    spec: &CrlSpec,
) -> Result<Vec<u8>, String> {
    let issuer = X509Cert::parse(issuer_der)?;
    let key = CertKey::P256(*issuer_secret);
    let algorithm = key.signature_algorithm();
    let mut fields = vec![
        der_unsigned_integer(&[1]), // v2
        algorithm.clone(),
        issuer.subject_raw,
        der_time(spec.this_update_unix),
    ];
    fields.extend(spec.next_update_unix.map(der_time));
    if !spec.revoked.is_empty() {
        let entries: Vec<u8> = spec
            .revoked
            .iter()
            .flat_map(|(serial, at)| {
                let serial = der_unsigned_integer(&serial.to_be_bytes());
                der_tlv(TAG_SEQUENCE, &[serial, der_time(*at)].concat())
            })
            .collect();
        fields.push(der_tlv(TAG_SEQUENCE, &entries));
    }
    let crl_number = der_extension(20, false, &der_unsigned_integer(&[1]));
    fields.push(der_tlv(0xa0, &der_tlv(TAG_SEQUENCE, &crl_number)));
    let tbs = der_tlv(TAG_SEQUENCE, &fields.concat());
    let signature = der_octet_bit_string(&key.sign(&tbs)?);
    Ok(der_tlv(TAG_SEQUENCE, &[tbs, algorithm, signature].concat()))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OcspCertStatus {
    Good,
    Revoked { at_unix: i64 },
    Unknown,
}

/// Contents of a minted OCSP response about `leaf_der`, a certificate issued by `issuer_der`.
#[derive(Debug, Clone)]
pub struct OcspResponseSpec {
    pub leaf_der: Vec<u8>,
    pub issuer_der: Vec<u8>,
    /// A delegated responder's certificate to embed. `None` when the issuer signs.
    pub responder_der: Option<Vec<u8>>,
    pub status: OcspCertStatus,
    pub this_update_unix: i64,
    pub next_update_unix: Option<i64>,
    pub cert_id_hash: CertIdHash,
}

/// Mints a successful DER OCSPResponse signed with `signer_secret`.
pub fn mint_ocsp_response_p256(
    spec: &OcspResponseSpec,
    signer_secret: &[u8; 32],
) -> Result<Vec<u8>, String> {
    let generalized_time = |unix: i64| {
        let mut digits = format_unix_time(unix);
        digits.retain(|c| c.is_ascii_digit());
        der_tlv(TAG_GENERALIZED_TIME, format!("{digits}Z").as_bytes())
    };
    let (leaf, issuer) = (X509Cert::parse(&spec.leaf_der)?, X509Cert::parse(&spec.issuer_der)?);
    let responder = match &spec.responder_der {
        Some(der) => X509Cert::parse(der)?,
        None => issuer.clone(),
    };
    let status = match spec.status {
        OcspCertStatus::Good => der_tlv(0x80, &[]),
        OcspCertStatus::Revoked { at_unix } => der_tlv(0xa1, &generalized_time(at_unix)),
        OcspCertStatus::Unknown => der_tlv(0x82, &[]),
    };
    let mut single = vec![
        spec.cert_id_hash.der_cert_id(&leaf, &issuer),
        status,
        generalized_time(spec.this_update_unix),
    ];
    single.extend(spec.next_update_unix.map(|at| der_tlv(0xa0, &generalized_time(at))));
    let data = [
        der_tlv(0xa1, &responder.subject_raw), // responderID byName
        generalized_time(spec.this_update_unix),
        der_tlv(TAG_SEQUENCE, &der_tlv(TAG_SEQUENCE, &single.concat())),
    ];
    let tbs = der_tlv(TAG_SEQUENCE, &data.concat());
    let key = CertKey::P256(*signer_secret);
    let signature = der_octet_bit_string(&key.sign(&tbs)?);
    let mut basic = vec![tbs, key.signature_algorithm(), signature];
    basic.extend(spec.responder_der.as_ref().map(|der| der_tlv(0xa0, &der_tlv(TAG_SEQUENCE, der))));
    let basic = der_tlv(TAG_SEQUENCE, &basic.concat());

    let basic_type = der_oid(&[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x01, 0x01]);
    let bytes = [basic_type, der_tlv(TAG_OCTET_STRING, &basic)].concat();
    let response = [
        der_tlv(TAG_ENUMERATED, &[0]),
        der_tlv(0xa0, &der_tlv(TAG_SEQUENCE, &bytes)),
    ];
    Ok(der_tlv(TAG_SEQUENCE, &response.concat()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::std_pkgs::test_support::{
        TempDir, has_openssl, http_response, http_server, openssl,
    };

    fn unhex<const N: usize>(hex: &str) -> [u8; N] {
        hex_decode(hex).unwrap().try_into().unwrap()
    }

    #[test]
    fn aes128_gcm_matches_nist_sp800_38d_vectors_and_rejects_tampering() {
        let key = "feffe9928665731c6d6a8f9467308308";
        let nonce = "cafebabefacedbaddecaf888";
        let plaintext = "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255";
        let ciphertext = "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985";
        let zero_key = "00000000000000000000000000000000";
        let zero_nonce = "000000000000000000000000";
        // (key, nonce, aad, plaintext, ciphertext, tag): GCM specification test cases 1 to 4.
        let vectors = [
            (zero_key, zero_nonce, "", "", "", "58e2fccefa7e3061367f1d57a4e7455a"),
            (
                zero_key,
                zero_nonce,
                "",
                zero_key,
                "0388dace60b6a392f328c2b971b2fe78",
                "ab6e47d42cec13bdf53a67b21257bddf",
            ),
            (key, nonce, "", plaintext, ciphertext, "4d5c2af327cd64a62cf35abd2ba6fab4"),
            (
                key,
                nonce,
                "feedfacedeadbeeffeedfacedeadbeefabaddad2",
                &plaintext[..120],
                &ciphertext[..120],
                "5bc94fbc3221a5db94fae95ae7121a47",
            ),
        ];
        for (key, nonce, aad, plaintext, ciphertext, tag) in vectors {
            let (key, nonce) = (unhex(key), unhex(nonce));
            let aad = hex_decode(aad).unwrap();
            let plaintext = hex_decode(plaintext).unwrap();
            let sealed = aes128_gcm_seal(&key, &nonce, &aad, &plaintext);
            assert_eq!(hex_encode(&sealed), format!("{ciphertext}{tag}"));
            assert_eq!(aes128_gcm_open(&key, &nonce, &aad, &sealed).unwrap(), plaintext);

            for position in [0, sealed.len() - 1] {
                let mut tampered = sealed.clone();
                tampered[position] ^= 1;
                assert!(aes128_gcm_open(&key, &nonce, &aad, &tampered).is_err());
            }
            assert!(aes128_gcm_open(&key, &nonce, b"other aad", &sealed).is_err());
        }
        assert!(aes128_gcm_open(&[0; 16], &[0; 12], b"", &[0; 15]).is_err());

        let sealed = aes128_gcm_seal_b64(key, nonce, "hdr", "clarity").unwrap();
        assert_eq!(aes128_gcm_open_b64(key, nonce, "hdr", &sealed).unwrap(), "clarity");
        assert!(aes128_gcm_seal_b64("00", nonce, "", "").is_err());
    }

    #[test]
    fn sha384_and_hmac_sha384_match_fips180_and_rfc4231() {
        assert_eq!(
            hex_encode(&sha384_bytes(b"abc")),
            "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"
        );
        // RFC 4231 test cases 2 and 6 (key longer than one block).
        assert_eq!(
            hex_encode(&hmac_sha384_bytes(b"Jefe", b"what do ya want for nothing?")),
            "af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e8e2240ca5e69e2c78b3239ecfab21649"
        );
        assert_eq!(
            hex_encode(&hmac_sha384_bytes(
                &[0xaa; 131],
                b"Test Using Larger Than Block-Size Key - Hash Key First"
            )),
            "4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c60c2ef6ab4030fe8296248df163f44952"
        );
    }

    #[test]
    fn biguint_modexp_matches_small_and_fermat_results() {
        let int = |v: u64| BigUint::from_be_bytes(&v.to_be_bytes());
        assert_eq!(int(4).modexp(&int(13), &int(497)), Some(int(445)));
        assert_eq!(int(5).modexp(&int(0), &int(497)), Some(int(1)));
        assert_eq!(int(4).modexp(&int(13), &int(496)), None, "even modulus");
        assert_eq!(int(500).modexp(&int(13), &int(497)), None, "unreduced base");
        // Fermat: a^(p-1) = 1 mod p for the P-384 field prime.
        let p = BigUint::from_be_bytes(&limbs_to_be_bytes(&p384().field.m));
        let mut exponent = p384().field.m;
        exponent[0] -= 1;
        let exponent = BigUint::from_be_bytes(&limbs_to_be_bytes(&exponent));
        assert_eq!(int(7).modexp(&exponent, &p), Some(int(1)));
    }

    const RFC6979_SECRET: &str = "c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721";

    #[test]
    fn ecdsa_p256_matches_rfc6979_and_rejects_tampering() {
        let secret = unhex(RFC6979_SECRET);
        let public = p256_public_key(&secret).unwrap();
        assert_eq!(
            hex_encode(&public),
            "0460fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb67903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299"
        );
        // RFC 6979 §A.2.5, SHA-256.
        let vectors = [
            (
                "sample",
                "efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716",
                "f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8",
            ),
            (
                "test",
                "f1abb023518351cd71d881567b1ea663ed3efcf6c5132b354f28d3b0b7d38367",
                "019f4113742a2b14bd25926b49c649155f267e60d3814b4c0cc84250e46f0083",
            ),
        ];
        for (msg, r, s) in vectors {
            let sig = p256_ecdsa_sign(&secret, msg.as_bytes()).unwrap();
            let (sig_r, sig_s) = parse_ecdsa_signature(&sig).unwrap();
            assert_eq!(BigUint::from_be_bytes(sig_r), BigUint::from_be_bytes(&unhex::<32>(r)));
            assert_eq!(BigUint::from_be_bytes(sig_s), BigUint::from_be_bytes(&unhex::<32>(s)));
            assert!(p256_ecdsa_verify(&public, msg.as_bytes(), &sig));
            assert!(!p256_ecdsa_verify(&public, b"other", &sig));
            let mut tampered = sig.clone();
            *tampered.last_mut().unwrap() ^= 1;
            assert!(!p256_ecdsa_verify(&public, msg.as_bytes(), &tampered));
        }
        let mut off_curve = public;
        off_curve[64] ^= 1;
        let sig = p256_ecdsa_sign(&secret, b"sample").unwrap();
        assert!(!p256_ecdsa_verify(&off_curve, b"sample", &sig));
        assert!(!p256_ecdsa_verify(&public, b"sample", &[0x30, 0x06, 2, 1, 0, 2, 1, 0]));
        assert!(p256_public_key(&[0; 32]).is_err());
        assert!(p256_public_key(&[0xff; 32]).is_err());
    }

    #[test]
    fn ecdsa_p384_verifies_rfc6979_vector() {
        // RFC 6979 §A.2.6, SHA-384, message "sample".
        let public = hex_decode("04ec3a4e415b4e19a4568618029f427fa5da9a8bc4ae92e02e06aae5286b300c64def8f0ea9055866064a254515480bc138015d9b72d7d57244ea8ef9ac0c621896708a59367f9dfb9f54ca84b3f1c9db1288b231c3ae0d4fe7344fd2533264720").unwrap();
        let r = hex_decode("94edbb92a5ecb8aad4736e56c691916b3f88140666ce9fa73d64c4ea95ad133c81a648152e44acf96e36dd1e80fabe46").unwrap();
        let s = hex_decode("99ef4aeb15f178cea1fe40db2603138f130e740a19624526203b6351d0a3a94fa329c145786e679e7b82c71a38628ac8").unwrap();
        let sig = der_tlv(
            TAG_SEQUENCE,
            &[der_unsigned_integer(&r), der_unsigned_integer(&s)].concat(),
        );
        assert!(p384_ecdsa_verify(&public, HashAlg::Sha384, b"sample", &sig));
        assert!(!p384_ecdsa_verify(&public, HashAlg::Sha384, b"Sample", &sig));
        assert!(!p384_ecdsa_verify(&public, HashAlg::Sha256, b"sample", &sig));
    }

    #[test]
    fn p256_ecdh_agrees_and_rejects_invalid_points() {
        let (a, b) = ([3u8; 32], [9u8; 32]);
        let (pub_a, pub_b) = (p256_public_key(&a).unwrap(), p256_public_key(&b).unwrap());
        assert_eq!(p256_ecdh(&a, &pub_b).unwrap(), p256_ecdh(&b, &pub_a).unwrap());
        assert!(p256_ecdh(&a, &[4; 65]).is_err());
        assert!(p256_ecdh(&a, &pub_b[..64]).is_err());
    }

    /// Project Wycheproof `rsa_signature_2048_sha256` and `rsa_pss_2048_sha256_mgf1_32`, which
    /// share this key. RFC 8017 defines the schemes but publishes no vectors.
    const RSA_N: &str = "00a2b451a07d0aa5f96e455671513550514a8a5b462ebef717094fa1fee82224e637f9746d3f7cafd31878d80325b6ef5a1700f65903b469429e89d6eac8845097b5ab393189db92512ed8a7711a1253facd20f79c15e8247f3d3e42e46e48c98e254a2fe9765313a03eff8f17e1a029397a1fa26a8dce26f490ed81299615d9814c22da610428e09c7d9658594266f5c021d0fceca08d945a12be82de4d1ece6b4c03145b5d3495d4ed5411eb878daf05fd7afc3e09ada0f1126422f590975a1969816f48698bcbba1b4d9cae79d460d8f9f85e7975005d9bc22c4e5ac0f7c1a45d12569a62807d3b9a02e5a530e773066f453d1f5b4c2e9cf7820283f742b9d5";
    const RSA_PKCS1_MSG: &str = "54657374";
    const RSA_PKCS1_SIG: &str = "264491e844c119f14e425c03282139a558dcdaeb82a4628173cd407fd319f9076eaebc0dd87a1c22e4d17839096886d58a9d5b7f7aeb63efec56c45ac7bead4203b6886e1faa90e028ec0ae094d46bf3f97efdd19045cfbc25a1abda2432639f9876405c0d68f8edbf047c12a454f7681d5d5a2b54bd3723d193dbad4338baad753264006e2d08931c4b8bb79aa1c9cad10eb6605f87c5831f6e2b08e002f9c6f21141f5841d92727dd3e1d99c36bc560da3c9067df99fcaf818941f72588be33032bad22caf6704223bb114d575b6d02d9d222b580005d930e8f40cce9f672eebb634a20177d84351627964b83f2053d736a84ab1a005f63bd5ba943de6205c";
    const RSA_PSS_MSG: &str = "54657374";
    const RSA_PSS_SIG: &str = "401eb03cdb47ca88033e3030f6bdecbac8f5c8fc1dd6a13d23d379ed9a2b309891d13d74fea9d21d159b9e6d8f37efa2489962e24555f56dd434ff1d31ce4f9f5abd3f22cbea8b691d6a11e44efb83e2bca155e6a164325e0fde2a8865afd5c9f51161a9d615f62af7ec2e31b3e5ab649c164490d31d88cfae35b84aea7925690f929a144b6d2f48e8fb894a52deecd1b9a6496990c4ecf1588699a42cacd10c53af350514e4291ea9a058e77f101e32c1c0cefa61d945f7bc931f8bd19e7ba3169358a60e5a8b0123bc3199b9fdcafe8e519c41ba675491a27b85e44ef2d77277c10fe107293c8290186913bc9a99b640d8da041b64f31eab1d35920985f4a5";

    #[test]
    fn rsa_pkcs1v15_and_pss_verify_vectors_and_reject_tampering() {
        type Verify = fn(&BigUint, &BigUint, HashAlg, &[u8], &[u8]) -> bool;
        let n = BigUint::from_be_bytes(&hex_decode(RSA_N).unwrap());
        let e = BigUint::from_be_bytes(&[1, 0, 1]);
        let schemes: [(Verify, Verify, &str, &str); 2] = [
            (rsa_pkcs1v15_verify, rsa_pss_verify, RSA_PKCS1_MSG, RSA_PKCS1_SIG),
            (rsa_pss_verify, rsa_pkcs1v15_verify, RSA_PSS_MSG, RSA_PSS_SIG),
        ];
        for (verify, other_scheme, msg, sig) in schemes {
            let (msg, sig) = (hex_decode(msg).unwrap(), hex_decode(sig).unwrap());
            assert!(verify(&n, &e, HashAlg::Sha256, &msg, &sig));
            assert!(!verify(&n, &e, HashAlg::Sha384, &msg, &sig));
            assert!(!verify(&n, &e, HashAlg::Sha256, b"other message", &sig));
            assert!(!other_scheme(&n, &e, HashAlg::Sha256, &msg, &sig));
            assert!(!verify(&n, &e, HashAlg::Sha256, &msg, &sig[1..]));
            let mut tampered = sig.clone();
            tampered[100] ^= 1;
            assert!(!verify(&n, &e, HashAlg::Sha256, &msg, &tampered));
        }
    }

    const NOW: i64 = 1_800_000_000; // 2027-01-15
    const YEAR: i64 = 365 * 86_400;

    fn spec(subject: &str, issuer: &str, is_ca: bool) -> CertSpec {
        CertSpec {
            subject_cn: subject.to_string(),
            issuer_cn: issuer.to_string(),
            serial: 7,
            not_before_unix: NOW - YEAR,
            not_after_unix: NOW + YEAR,
            is_ca,
            path_len: None,
            san_dns: Vec::new(),
            san_ips: Vec::new(),
        }
    }

    struct TestPki {
        root_key: CertKey,
        intermediate_key: CertKey,
        leaf_key: CertKey,
        root: X509Cert,
        intermediate: CertSpec,
        leaf: CertSpec,
    }

    impl TestPki {
        fn new(key: fn([u8; 32]) -> CertKey) -> Self {
            let (root_key, intermediate_key, leaf_key) = (key([1; 32]), key([2; 32]), key([3; 32]));
            let root = mint_x509_v3(&spec("Root", "Root", true), &root_key, &root_key).unwrap();
            Self {
                root: X509Cert::parse(&root).unwrap(),
                root_key,
                intermediate_key,
                leaf_key,
                intermediate: CertSpec {
                    path_len: Some(0),
                    ..spec("Intermediate", "Root", true)
                },
                leaf: CertSpec {
                    san_dns: vec!["clarity.test".to_string(), "*.clarity.dev".to_string()],
                    san_ips: vec!["10.1.2.3".parse().unwrap(), "::1".parse().unwrap()],
                    ..spec("Leaf", "Intermediate", false)
                },
            }
        }

        fn both() -> [Self; 2] {
            [Self::new(CertKey::P256), Self::new(CertKey::Ed25519)]
        }

        fn chain(&self, leaf: &CertSpec, intermediate: &CertSpec) -> Vec<Vec<u8>> {
            vec![
                mint_x509_v3(leaf, &self.leaf_key, &self.intermediate_key).unwrap(),
                mint_x509_v3(intermediate, &self.intermediate_key, &self.root_key).unwrap(),
            ]
        }

        fn valid_chain(&self) -> Vec<Vec<u8>> {
            self.chain(&self.leaf, &self.intermediate)
        }

        fn verify(&self, chain: &[Vec<u8>], host: &str) -> Result<X509VerifyReport, String> {
            verify_x509_chain(chain, std::slice::from_ref(&self.root), host, NOW)
        }
    }

    fn assert_rejected(result: Result<X509VerifyReport, String>, reason: &str) {
        let error = result.expect_err(reason);
        assert!(error.contains(reason), "expected '{reason}', got '{error}'");
    }

    #[test]
    fn three_cert_chain_accepts_valid_names_with_p256_and_ed25519() {
        for pki in TestPki::both() {
            let chain = pki.valid_chain();
            for host in ["clarity.test", "CLARITY.test.", "api.clarity.dev", "10.1.2.3", "[::1]"] {
                let report = pki.verify(&chain, host).unwrap();
                assert_eq!(report.path_subjects, ["Leaf", "Intermediate", "Root"]);
            }
            for host in ["a.b.clarity.dev", "clarity.dev", "evil.test", "10.1.2.4", "Leaf", ""] {
                assert_rejected(pki.verify(&chain, host), "hostname");
            }

            // The chain may also include the root, be out of order, or carry unrelated extras.
            let root_der = pki.root.der.clone();
            let shuffled = vec![chain[0].clone(), root_der, chain[1].clone()];
            pki.verify(&shuffled, "clarity.test").unwrap();
        }
    }

    #[test]
    fn chain_rejects_validity_signature_trust_and_ca_violations() {
        for pki in TestPki::both() {
            let reject = |chain: &[Vec<u8>], reason: &str| {
                assert_rejected(pki.verify(chain, "clarity.test"), reason);
            };
            let expired = CertSpec {
                not_after_unix: NOW - 1,
                ..pki.leaf.clone()
            };
            reject(&pki.chain(&expired, &pki.intermediate), "expired");
            let future = CertSpec {
                not_before_unix: NOW + 1,
                ..pki.leaf.clone()
            };
            reject(&pki.chain(&future, &pki.intermediate), "not valid before");
            let expired_ca = CertSpec {
                not_after_unix: NOW - 1,
                ..pki.intermediate.clone()
            };
            reject(&pki.chain(&pki.leaf, &expired_ca), "expired");
            let not_ca = CertSpec {
                is_ca: false,
                ..pki.intermediate.clone()
            };
            reject(&pki.chain(&pki.leaf, &not_ca), "not a CA");

            let valid = pki.valid_chain();
            reject(&valid[..1], "not anchored in a trusted root CA");
            reject(&[], "empty");

            let mut bad_signature = valid.clone();
            let last = bad_signature[0].len() - 1;
            bad_signature[0][last] ^= 1;
            reject(&bad_signature, "signature verification failed");

            // Change one byte of the leaf's CN inside the signed TBSCertificate.
            let mut bad_tbs = valid.clone();
            let cn = bad_tbs[0].windows(4).position(|w| w == b"Leaf").unwrap();
            bad_tbs[0][cn] = b'H';
            reject(&bad_tbs, "signature verification failed");
        }
    }

    #[test]
    fn chain_rejects_untrusted_and_impersonated_roots() {
        let pki = TestPki::new(CertKey::P256);
        let mut chain = pki.valid_chain();
        chain.push(pki.root.der.clone());
        let mint_root = |name: &str| {
            let key = CertKey::P256([77; 32]);
            let der = mint_x509_v3(&spec(name, name, true), &key, &key).unwrap();
            X509Cert::parse(&der).unwrap()
        };
        let verify = |roots: &[X509Cert]| verify_x509_chain(&chain, roots, "clarity.test", NOW);
        assert_rejected(verify(&[]), "not anchored in a trusted root CA");
        assert_rejected(verify(&[mint_root("Other")]), "not anchored in a trusted root CA");
        // Same distinguished name as the real root, but a different key.
        assert_rejected(verify(&[mint_root("Root")]), "signature verification failed");
    }

    #[test]
    fn chain_enforces_path_length_and_name_constraints() {
        let pki = TestPki::new(CertKey::Ed25519);
        // Root -> Intermediate (pathLen 0) -> Sub -> Leaf breaks the intermediate's limit.
        let sub_key = CertKey::Ed25519([4; 32]);
        let sub = spec("Sub", "Intermediate", true);
        let leaf = CertSpec {
            issuer_cn: "Sub".to_string(),
            ..pki.leaf.clone()
        };
        let chain_with = |intermediate: &CertSpec| {
            vec![
                mint_x509_v3(&leaf, &pki.leaf_key, &sub_key).unwrap(),
                mint_x509_v3(&sub, &sub_key, &pki.intermediate_key).unwrap(),
                mint_x509_v3(intermediate, &pki.intermediate_key, &pki.root_key).unwrap(),
            ]
        };
        assert_rejected(
            pki.verify(&chain_with(&pki.intermediate), "clarity.test"),
            "path length",
        );
        let unlimited = CertSpec {
            path_len: None,
            ..pki.intermediate.clone()
        };
        pki.verify(&chain_with(&unlimited), "clarity.test").unwrap();

        let constraints = NameConstraints {
            permitted: GeneralSubtrees {
                dns: vec!["clarity.dev".to_string()],
                ip: vec![vec![10, 0, 0, 0, 255, 0, 0, 0]],
                ..Default::default()
            },
            excluded: GeneralSubtrees {
                dns: vec!["secret.clarity.dev".to_string()],
                ..Default::default()
            },
        };
        assert!(constraints.allows_dns("api.clarity.dev"));
        assert!(!constraints.allows_dns("notclarity.dev"));
        assert!(!constraints.allows_dns("a.secret.clarity.dev"));
        assert!(constraints.allows_ip(&"10.9.9.9".parse().unwrap()));
        assert!(!constraints.allows_ip(&"11.0.0.1".parse().unwrap()));
        assert!(!constraints.allows_ip(&"::1".parse().unwrap()));
    }

    #[test]
    fn common_name_is_used_only_without_a_san_extension() {
        let key = CertKey::Ed25519([5; 32]);
        let mint = |spec: &CertSpec| X509Cert::parse(&mint_x509_v3(spec, &key, &key).unwrap()).unwrap();
        let without_san = spec("legacy.test", "legacy.test", false);
        assert!(mint(&without_san).matches_hostname("legacy.test"));
        let with_san = CertSpec {
            san_dns: vec!["new.test".to_string()],
            ..without_san
        };
        assert!(!mint(&with_san).matches_hostname("legacy.test"));
        assert!(mint(&with_san).matches_hostname("new.test"));
    }

    #[test]
    fn parser_survives_truncation_and_corruption() {
        let pki = TestPki::new(CertKey::P256);
        let der = &pki.valid_chain()[0];
        for len in 0..der.len() {
            assert!(X509Cert::parse(&der[..len]).is_err());
        }
        for i in 0..der.len() {
            let mut corrupt = der.clone();
            corrupt[i] ^= 0xff;
            let _ = X509Cert::parse(&corrupt);
        }
        for time in ["250101000000Z", "250230000000Z", "2501010000Z", "250101000000+"] {
            let tlv = Tlv {
                tag: TAG_UTC_TIME,
                body: time.as_bytes(),
                raw: &[],
            };
            let expected = (time == "250101000000Z").then_some(1_735_689_600);
            assert_eq!(parse_time(&tlv).ok(), expected);
        }
    }

    /// Made with OpenSSL 4.0.3 for `localhost`: an RSA-2048 leaf signed by a P-384 intermediate
    /// (ECDSA-SHA384), signed by an RSA-2048 root (PKCS#1 v1.5 SHA-384).
    const OPENSSL_RSA_CHAIN: &str = "\
-----BEGIN CERTIFICATE-----
MIICKTCCAbCgAwIBAgIUBKoA8XEkfN2ehgGtfX5wZTb+6cEwCgYIKoZIzj0EAwMw
DjEMMAoGA1UEAwwDaW50MCAXDTI2MTIyNzIwMDQyM1oYDzIwNTEwODE4MjAwNDIz
WjAPMQ0wCwYDVQQDDARscnNhMIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKC
AQEAuHRMUOOvJ9nfPA+CQBSjuwGHi+9g42KLEcW/72IDkHlb1MpwtNg2gJHl32RU
Zsol7KZ8xN6KulyFqNhKUkpZHyErH4B2dTxivLN937KeLfhtlpgyqMnCt+jAB9XU
RvnUxk+iA6zJGVCKvoUXeGbf+8guhQMbQsKq33Fye4qi7vn5L1WBhAZqFM6BdKM9
lJFRJ8A++CGMUbH+n4+yoDFH9zadDtGM1kxsWEUdGTdgYDIiSovn+XgcBpS5HWAi
7cDmJeOh59hHWa11pnfwK3aTFNATbMLPZ8ljWIMkmK4g4PSnnO8AnnPRV1fltpHc
WHG4MmfbQ3oO6QQwEGZcZhssbQIDAQABox4wHDAaBgNVHREEEzARgglsb2NhbGhv
c3SHBH8AAAEwCgYIKoZIzj0EAwMDZwAwZAIwCPiy0pWWpBDkKMNqM23ZUMaq00Qk
FM6QrPqDX5gwLmqeA26UNdVgFzgApNuhpsZRAjBUjT2bWuqXUmXvqEwaUgwvLhvl
x7ZH3isotVm8gvBwLA2rJAh/+ZBNs7NtAC4hQyM=
-----END CERTIFICATE-----
-----BEGIN CERTIFICATE-----
MIICIjCCAQqgAwIBAgIUI8otxD1lfexBbR/OAc0pAoTEQKgwDQYJKoZIhvcNAQEM
BQAwDzENMAsGA1UEAwwEcm9vdDAgFw0yNjEyMjcyMDA0MjNaGA8yMDUxMDgxODIw
MDQyM1owDjEMMAoGA1UEAwwDaW50MHYwEAYHKoZIzj0CAQYFK4EEACIDYgAENCdX
17vJlMDjvI6+gMtZwnStA4Wx9mSjj3lgZMyCO3VPz5wQ60sNVxsf8M19vhrdcHr5
GnGiUn+AY5A5QMtFnujnCnZeTx9nevPV2qjY4HEiG49bARS9XVkDFR7AhmgPoyMw
ITAPBgNVHRMBAf8EBTADAQH/MA4GA1UdDwEB/wQEAwIBBjANBgkqhkiG9w0BAQwF
AAOCAQEAAhiKGFIm2lToH7AVwlNv1lMZfqLXUIicYAv1sD/MqJdcB+69v3DGeqig
H+m3AQd5R+7GGUiYSpPPiLMmiuiDH+2b11MP61gUgwBslpG/LfiGBIw++Rnb0FNw
8rXa2Xf5HWnts4a23jW+LpLJY/71oiPOs5OC6l0SYHxBQfYZmFuUCofBCOgVyUtE
6J05UPBw6tX6g/rRfwu4i5CpddOjTlntNnPV5h7YHXZzzRCoM2ZyrlnCxE5ktCZB
t/FKOBXgyieYEtykzgpXtJ3wOhcW2tfDFZ4jLMli630bJQSl4o81nfZL/Ut5h8l/
UimvSL3MD3D0x6X2BJ5u1JMHkii04A==
-----END CERTIFICATE-----
";
    const OPENSSL_RSA_ROOT: &str = "\
-----BEGIN CERTIFICATE-----
MIIC0TCCAbmgAwIBAgIUBxA0+lNRDO1YrC0UpfyflmzKD08wDQYJKoZIhvcNAQEL
BQAwDzENMAsGA1UEAwwEcm9vdDAgFw0yNjEyMjcyMDA0MjNaGA8yMDUxMDgxODIw
MDQyM1owDzENMAsGA1UEAwwEcm9vdDCCASIwDQYJKoZIhvcNAQEBBQADggEPADCC
AQoCggEBAI7kKDgvZ6Z+8dP7+yhZmSd4OXmMjqiH02IkU9DSzGtTXOP7Z6N3aX//
67X7bzSCiV9gpxRjGFstKgx7SazpdjScDyS+1Wwx24JzSr77WiQRjRKRUfX34oDl
M9izno347H7RV3aNjy/2AhJc8awcDTcymcoQ4iK+NzrqKDT9cu1JCpgRITMnuVNA
H2jLfAGygqHLeBDGNLMhm+MPyKeMHgCFL1lE2yFPJa03xXipekjhgYxMchE75sZk
dZ8BOJBJGrDaKsogHzQLX6BvvTDfCM7yv5Ea4XreOItEk8nhZqsQSbxl6ZgDyo54
SNBcDZY4AOFgNEshFTHqWAOdlSnfvEUCAwEAAaMjMCEwDwYDVR0TAQH/BAUwAwEB
/zAOBgNVHQ8BAf8EBAMCAQYwDQYJKoZIhvcNAQELBQADggEBAEZ8TVAaUladqW9b
4rQowEE2B/P+BphXfEmAmgE1+ni0NmFwJZ+DPhusRRL6j+l8GsDi8GJ1eruQ3/Rg
wRc2f+AtLU+j2rRDlJXQwQ8gOEuFNpdDfFQ/4aq4kWFA/RsxaWopyYvIwsaCYNcf
hzq3oND4NpNjKkVxUK35e5zvy2PpqvoHD8TItIRhAkUZQCFqny6yOkInm6tKBO9a
R/CU8rLLUgrhrSrPXnNqwDnaiBPUmvbpEu4ZvLHuyUmsbCEuk0deA9eg4hnxnDYe
P9DuG+0lirCfB9+m0kQKsAtX8TdctgOuPTDelRQCdkEo3Sy/wbj991k1PFZKX7ju
s3Jy7ks=
-----END CERTIFICATE-----
";
    /// A P-256 leaf signed by an RSA-2048 root with RSA-PSS SHA-256.
    const OPENSSL_PSS_LEAF: &str = "\
-----BEGIN CERTIFICATE-----
MIICazCCAR+gAwIBAgIUWAFxWUE7Xm3HfX8W/95s2m8bbo4wQQYJKoZIhvcNAQEK
MDSgDzANBglghkgBZQMEAgEFAKEcMBoGCSqGSIb3DQEBCDANBglghkgBZQMEAgEF
AKIDAgEgMBIxEDAOBgNVBAMMB3Bzc3Jvb3QwIBcNMjYxMjI3MjAwNDIzWhgPMjA1
MTA4MTgyMDA0MjNaMA4xDDAKBgNVBAMMA2xlYzBZMBMGByqGSM49AgEGCCqGSM49
AwEHA0IABCYoHD2gHt+OAkyT088dgt7Ai7nYHHVqwBukT1OR3Vk/prbJmgBuTYPy
dvM9ziPSOKaq0SO1Dfv8jzUVhsWchAejHjAcMBoGA1UdEQQTMBGCCWxvY2FsaG9z
dIcEfwAAATBBBgkqhkiG9w0BAQowNKAPMA0GCWCGSAFlAwQCAQUAoRwwGgYJKoZI
hvcNAQEIMA0GCWCGSAFlAwQCAQUAogMCASADggEBAHJ+v/I3iue75sbpJigommVQ
qQGZN5IKb3qNXH3+dxehJN6gRY9tiJ5TBBqbLrMmaWWG2az8XyTaCpiAqIGl6qP4
Vl+zHSr+XrogUAJdM3Hll5IPlT5Dg1Z5OntzwTZBCvttloT+2pC806RP2R9jwczv
ghWZ2L2e9G6bO1yZavzVANPqzmCtTum2y8S+/R7KQvVwiTjL1DoGnRKfgycexJiH
xU03tbdoFBylIUfcRpgyMDm95N692nCCmkD0mjq+1GLpLXoZIHnznhvQlCuAG80D
Tm6v9tr/0HYlyb4pb+TiNb1Zu7bbifvszBhtVPeZzLZhUnXPCkh5M346pTHx32I=
-----END CERTIFICATE-----
";
    const OPENSSL_PSS_ROOT: &str = "\
-----BEGIN CERTIFICATE-----
MIIDPzCCAfOgAwIBAgIUV3GWZn+6lo/pQsGWDhrAI/Og4iwwQQYJKoZIhvcNAQEK
MDSgDzANBglghkgBZQMEAgIFAKEcMBoGCSqGSIb3DQEBCDANBglghkgBZQMEAgIF
AKIDAgEwMBIxEDAOBgNVBAMMB3Bzc3Jvb3QwIBcNMjYxMjI3MjAwNDIzWhgPMjA1
MTA4MTgyMDA0MjNaMBIxEDAOBgNVBAMMB3Bzc3Jvb3QwggEiMA0GCSqGSIb3DQEB
AQUAA4IBDwAwggEKAoIBAQCik9E+EVQvV9GkqmFxdojvLdyaAsa7BtsZ/Rr6FIWS
G+P8mDr21INHUti4l/0TY4NqhBtwqCnigZsaSBO8lfWXzwaJ9sXGcbK56qOGDzTA
PRfb+uLIOhY9+2CPRN3y6avvZWh5rtc6bPXS/4Vg//1V+bJWTvrcs1pRqRzUrjkD
0wz0k70b5kkfwXDbp2celiLDNGGWrH2Imlo3WcjeuexOpZXVnSr1SQ87QgldI0vM
hbjin2j8fmLbVw/PX/8umXtHO5tdYk+pyt7phE/OsGglJmb4Jaop0uQd93/vopwk
Cm9wb2u2Q5so8TWdJJaUgDDgILl7cmZL8Ctzfg2I0neZAgMBAAGjIzAhMA8GA1Ud
EwEB/wQFMAMBAf8wDgYDVR0PAQH/BAQDAgEGMEEGCSqGSIb3DQEBCjA0oA8wDQYJ
YIZIAWUDBAICBQChHDAaBgkqhkiG9w0BAQgwDQYJYIZIAWUDBAICBQCiAwIBMAOC
AQEAFPPnV+LA0WtYqkwbZjCLy3bOlWBjlBZkicoO/323rNppiipeTMpR6IiCxcis
83AUhC0Ew+teCN4uxGVnjBd9/B5k2785PuGrnUsnNbpeqviYBs1RoKtwcXxI1tSU
fBMjYhaPzFNNLPGwk2KzOQnExvgmFA3OL4GyeDRFSi4uqN7I6xzz/co3nK3Cqd2X
GQhqyAmW1liIaay3VyBCTs27WzOLQkhSCOdX96dXPV+rMFysTMj4S2ILBGy/KB/r
MDgzaKuFw628qnvEjnNHd5p25988ytU8xxLj3lqIFOo3BuCEIsh2n4GbFHCZJPB6
tssOhHbdUOntuYF+zlsl0KthwQ==
-----END CERTIFICATE-----
";

    #[test]
    fn openssl_rsa_p384_and_pss_chains_verify() {
        let verify = |chain: &str, root: &str| {
            let roots = parse_root_cas(root).unwrap();
            verify_x509_chain(&parse_pem_certs(chain).unwrap(), &roots, "localhost", NOW)
        };
        let report = verify(OPENSSL_RSA_CHAIN, OPENSSL_RSA_ROOT).unwrap();
        assert_eq!(report.path_subjects, ["lrsa", "int", "root"]);
        assert_eq!(report.leaf_sig_alg, "ECDSA-SHA384");
        let report = verify(OPENSSL_PSS_LEAF, OPENSSL_PSS_ROOT).unwrap();
        assert_eq!(report.leaf_sig_alg, "RSA-PSS-SHA256");
        assert_rejected(
            verify(OPENSSL_RSA_CHAIN, OPENSSL_PSS_ROOT),
            "not anchored in a trusted root CA",
        );
    }

    #[test]
    fn pem_round_trips_and_system_roots_load() {
        let der = TestPki::new(CertKey::P256).root.der;
        let pem = format!("comment\n{0}{0}", pem_encode_cert(&der));
        assert_eq!(parse_pem_certs(&pem).unwrap(), [der.clone(), der]);
        assert!(parse_pem_certs("not pem").is_err());
        assert!(parse_pem_certs(&pem[..pem.len() - 20]).is_err());
        if std::path::Path::new("/etc/ssl/certs/ca-certificates.crt").exists() {
            assert!(!load_system_root_cas().unwrap().is_empty());
        }
    }

    /// The FIPS 197 §5.1.1 definition: inversion in GF(2^8), then the affine transform.
    fn sbox_by_definition(input: u8) -> u8 {
        let multiply = |mut a: u8, mut b: u8| {
            let mut product = 0;
            while b != 0 {
                product ^= if b & 1 == 1 { a } else { 0 };
                a = (a << 1) ^ if a & 0x80 != 0 { 0x1b } else { 0 };
                b >>= 1;
            }
            product
        };
        let inverse = (1..=255).find(|&c| multiply(input, c) == 1).unwrap_or(0);
        (0..5).fold(0x63, |acc, turn| acc ^ inverse.rotate_left(turn))
    }

    #[test]
    fn sbox_circuit_matches_the_fips197_definition_for_every_byte() {
        for start in [0u8, 128] {
            let input: [u8; AES_BATCH_BYTES] = std::array::from_fn(|i| start + i as u8);
            let mut planes = aes_bitslice(&input);
            assert_eq!(aes_unbitslice(&planes), input);
            aes_sub_bytes(&mut planes);
            assert_eq!(aes_unbitslice(&planes), input.map(sbox_by_definition));
        }
    }

    #[test]
    fn aes_matches_fips197_appendix_c_and_batches_match_single_blocks() {
        let plaintext = unhex("00112233445566778899aabbccddeeff");
        let key: [u8; 32] = std::array::from_fn(|i| i as u8);
        let aes128 = Aes128Gcm::new(&std::array::from_fn(|i| i as u8));
        let aes256 = Aes256Gcm::new(&key);
        assert_eq!(
            hex_encode(&aes128.encrypt_block(&plaintext)),
            "69c4e0d86a7b0430d8cdb78070b4c55a"
        );
        assert_eq!(
            hex_encode(&aes256.encrypt_block(&plaintext)),
            "8ea2b7ca516745bfeafc49904b496089"
        );
        let blocks: [u8; AES_BATCH_BYTES] = std::array::from_fn(|i| (i * 7) as u8);
        let one_by_one: Vec<u8> = blocks
            .chunks_exact(16)
            .flat_map(|block| aes256.encrypt_block(block.try_into().unwrap()))
            .collect();
        assert_eq!(aes256.encrypt_batch(&blocks).to_vec(), one_by_one);
        // Every length around the block and batch boundaries round-trips.
        for len in (0..=33).chain(120..=136).chain([255, 256, 257]) {
            let message = vec![0xa5; len];
            let sealed = aes256.seal(&[9; 12], b"aad", &message);
            assert_eq!(sealed.len(), len + 16);
            assert_eq!(aes256.open(&[9; 12], b"aad", &sealed).unwrap(), message);
        }
    }

    #[test]
    fn aes256_gcm_matches_nist_sp800_38d_vectors_and_rejects_tampering() {
        let key = "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308";
        let nonce = "cafebabefacedbaddecaf888";
        let plaintext = "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255";
        let ciphertext = "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662898015ad";
        let zero_key = "0".repeat(64);
        let zero_nonce = "0".repeat(24);
        // (key, nonce, aad, plaintext, ciphertext, tag): GCM specification test cases 13 to 16.
        let vectors = [
            (&*zero_key, &*zero_nonce, "", "", "", "530f8afbc74536b9a963b4f1c4cb738b"),
            (
                &zero_key,
                &zero_nonce,
                "",
                &zero_key[..32],
                "cea7403d4d606b6e074ec5d3baf39d18",
                "d0d1c8a799996bf0265b98b5d48ab919",
            ),
            (key, nonce, "", plaintext, ciphertext, "b094dac5d93471bdec1a502270e3cc6c"),
            (
                key,
                nonce,
                "feedfacedeadbeeffeedfacedeadbeefabaddad2",
                &plaintext[..120],
                &ciphertext[..120],
                "76fc6ece0f4e1768cddf8853bb2d551b",
            ),
        ];
        for (key, nonce, aad, plaintext, ciphertext, tag) in vectors {
            let (key, nonce) = (unhex(key), unhex(nonce));
            let aad = hex_decode(aad).unwrap();
            let plaintext = hex_decode(plaintext).unwrap();
            let sealed = aes256_gcm_seal(&key, &nonce, &aad, &plaintext);
            assert_eq!(hex_encode(&sealed), format!("{ciphertext}{tag}"));
            assert_eq!(aes256_gcm_open(&key, &nonce, &aad, &sealed).unwrap(), plaintext);
            for position in 0..sealed.len() {
                let mut tampered = sealed.clone();
                tampered[position] ^= 1;
                assert!(aes256_gcm_open(&key, &nonce, &aad, &tampered).is_err());
            }
            assert!(aes256_gcm_open(&key, &nonce, b"other aad", &sealed).is_err());
        }
        assert!(aes256_gcm_open(&[0; 32], &[0; 12], b"", &[0; 15]).is_err());

        let sealed = aes256_gcm_seal_b64(key, nonce, "hdr", "clarity").unwrap();
        assert_eq!(aes256_gcm_open_b64(key, nonce, "hdr", &sealed).unwrap(), "clarity");
        assert!(aes256_gcm_open_b64(key, nonce, "other", &sealed).is_err());
        assert!(aes256_gcm_seal_b64(&key[..32], nonce, "", "").is_err(), "AES-128 key");
        assert!(aes256_gcm_seal_b64(key, "00", "", "").is_err());
    }

    /// Project Wycheproof `aes_gcm_test.json`: test cases 2, 100, 102, and the modified tags
    /// 130 and 131. (key, nonce, aad, message, ciphertext, tag, valid)
    #[test]
    fn aes_gcm_matches_wycheproof_vectors() {
        let vectors = [
            (
                "5b9604fe14eadba931b0ccf34843dab9",
                "921d2507fa8007b7bd067d34",
                "00112233445566778899aabbccddeeff",
                "001d0c231287c1182784554ca3a21908",
                "49d8b9783e911913d87094d1f63cc765",
                "1e348ba07cca2cf04c618cb4d43a5b92",
                true,
            ),
            (
                "b279f57e19c8f53f2f963f5f2519fdb7c1779be2ca2b3ae8e1128b7d6c627fc4",
                "98bc2c7438d5cd7665d76f6e",
                "c0",
                "fcc515b294408c8645c9183e3f4ecee5127846d1",
                "eb5500e3825952866d911253f8de860c00831c81",
                "ecb660e1fb0541ec41e8d68a64141b3a",
                true,
            ),
            (
                "f32364b1d339d82e4f132d8f4a0ec1ff7e746517fa07ef1a7f422f4e25a48194",
                "5a86a50a0e8a179c734b996d",
                "ab2ac7c44c60bdf8228c7884adb20184",
                "43891bccb522b1e72a6b53cf31c074e9d6c2df8e",
                "43dda832e942e286da314daa99bef5071d9d2c78",
                "c3922583476ced575404ddb85dd8cd44",
                true,
            ),
            (
                "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
                "505152535455565758595a5b",
                "",
                "202122232425262728292a2b2c2d2e2f",
                "b2061457c0759fc1749f174ee1ccadfa",
                "9de8fef6d8ab1bf1bf887232eab590dd",
                false,
            ),
            (
                "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
                "505152535455565758595a5b",
                "",
                "202122232425262728292a2b2c2d2e2f",
                "b2061457c0759fc1749f174ee1ccadfa",
                "9ee8fef6d8ab1bf1bf887232eab590dd",
                false,
            ),
        ];
        for (key, nonce, aad, message, ciphertext, tag, valid) in vectors {
            let nonce = unhex(nonce);
            let aad = hex_decode(aad).unwrap();
            let sealed = hex_decode(&format!("{ciphertext}{tag}")).unwrap();
            let (own, opened) = if key.len() == 32 {
                let cipher = Aes128Gcm::new(&unhex(key));
                let own = cipher.seal(&nonce, &aad, &hex_decode(message).unwrap());
                (own, cipher.open(&nonce, &aad, &sealed))
            } else {
                let cipher = Aes256Gcm::new(&unhex(key));
                let own = cipher.seal(&nonce, &aad, &hex_decode(message).unwrap());
                (own, cipher.open(&nonce, &aad, &sealed))
            };
            assert_eq!(own == sealed, valid);
            assert_eq!(opened.map(|m| hex_encode(&m)).ok().as_deref(), valid.then_some(message));
        }
    }

    const OPENSSL_SEC1_KEY: &str = "\
-----BEGIN EC PRIVATE KEY-----
MHcCAQEEIIlhdVyUqIcDEVLgfMFeBfR3Qit56ITojdR4Kx7axQMJoAoGCCqGSM49
AwEHoUQDQgAEm+1Y3F2fYtPiiKBp55E9ns4drDSGQDSbSa4eIoYfYpi5Hlin+XU9
yiXWCFrtTO9bJFnUJP7OtNpSBAkq1JF/Kw==
-----END EC PRIVATE KEY-----
";
    /// The same key as `OPENSSL_SEC1_KEY`.
    const OPENSSL_PKCS8_KEY: &str = "\
-----BEGIN PRIVATE KEY-----
MIGHAgEAMBMGByqGSM49AgEGCCqGSM49AwEHBG0wawIBAQQgiWF1XJSohwMRUuB8
wV4F9HdCK3nohOiN1HgrHtrFAwmhRANCAASb7VjcXZ9i0+KIoGnnkT2ezh2sNIZA
NJtJrh4ihh9imLkeWKf5dT3KJdYIWu1M71skWdQk/s602lIECSrUkX8r
-----END PRIVATE KEY-----
";
    const OPENSSL_SEC1_KEY_WITH_PARAMETERS: &str = "\
-----BEGIN EC PARAMETERS-----
BggqhkjOPQMBBw==
-----END EC PARAMETERS-----
-----BEGIN EC PRIVATE KEY-----
MHcCAQEEIChcNpHfJotjWmJ0hQOaf1Dr3+9Wzkx0Pz4pVOxBfhpQoAoGCCqGSM49
AwEHoUQDQgAEbqf/GYdzOt2ZMv8kQyrrWiHT5OvWMkUJ048RvWK+D+deQUQpdCvh
qhlGgDJ/eNzLnBH0WLyv74rVo/WGPHX9HA==
-----END EC PRIVATE KEY-----
";
    const OPENSSL_ED25519_KEY: &str = "\
-----BEGIN PRIVATE KEY-----
MC4CAQAwBQYDK2VwBCIEIOehAvy+c/vBlBr2LduK0L6W11G91/fxHypFoxHzDTIp
-----END PRIVATE KEY-----
";
    const OPENSSL_P384_KEY: &str = "\
-----BEGIN EC PRIVATE KEY-----
MIGkAgEBBDDjhCognfXkZNvjJvBdVsMOdRe5WHtg+3NFOARD+kxPArje52mByiUY
W0awwVf+30ugBwYFK4EEACKhZANiAASXuSSdoFqh+a15ZxsWXctmS4tzQPSpb8Kd
M92glsk8FPuBM3s4XEw0tW7GanwZ+DMzt8NB8/u53Udwjav15PlRlX+Xj2sGbE8O
d9H9FCZZo5ur/NPuzg3F6RKuAZT9lg4=
-----END EC PRIVATE KEY-----
";

    fn secret_hex(pem: &str) -> String {
        match parse_pem_private_key(pem).unwrap() {
            CertKey::P256(secret) => format!("p256:{}", hex_encode(&secret)),
            CertKey::Ed25519(seed) => format!("ed25519:{}", hex_encode(&seed)),
        }
    }

    #[test]
    fn private_keys_load_from_pkcs8_and_sec1_pem() {
        let p256 = "p256:8961755c94a887031152e07cc15e05f477422b79e884e88dd4782b1edac50309";
        assert_eq!(secret_hex(OPENSSL_SEC1_KEY), p256);
        assert_eq!(secret_hex(OPENSSL_PKCS8_KEY), p256);
        assert_eq!(
            secret_hex(OPENSSL_SEC1_KEY_WITH_PARAMETERS),
            "p256:285c3691df268b635a627485039a7f50ebdfef56ce4c743f3e2954ec417e1a50"
        );
        assert_eq!(
            secret_hex(OPENSSL_ED25519_KEY),
            "ed25519:e7a102fcbe73fbc1941af62ddb8ad0be96d751bdd7f7f11f2a45a311f30d3229"
        );
        // Our encoders produce exactly OpenSSL's bytes.
        let secret = unhex(&p256[5..]);
        assert_eq!(pem_encode_pkcs8_p256(&secret), OPENSSL_PKCS8_KEY);
        let seed = unhex(&secret_hex(OPENSSL_ED25519_KEY)[8..]);
        assert_eq!(pem_encode_pkcs8_ed25519(&seed), OPENSSL_ED25519_KEY);
    }

    #[test]
    fn private_key_loading_rejects_unusable_keys() {
        let reject = |pem: &str, reason: &str| {
            let error = parse_pem_private_key(pem).err().expect(reason);
            assert!(error.contains(reason), "expected '{reason}', got '{error}'");
        };
        reject("", "no PEM private key");
        reject(OPENSSL_P384_KEY, "unsupported EC private key curve");
        reject("-----BEGIN ENCRYPTED PRIVATE KEY-----\n", "encrypted");
        reject(&pem_encode_pkcs8_p256(&[0; 32]), "range");
        reject(&pem_encode_pkcs8_p256(&[0xff; 32]), "range");

        // A public key that belongs to another secret.
        let mut der = pem_decode(OPENSSL_PKCS8_KEY, PEM_PKCS8_KEY).unwrap().remove(0);
        *der.last_mut().unwrap() ^= 1;
        reject(&pem_encode(PEM_PKCS8_KEY, &der), "does not match its embedded public key");
        for len in 0..der.len() {
            assert!(parse_pkcs8_key(&der[..len]).is_err());
        }
    }

    #[test]
    fn openssl_loads_minted_private_keys() {
        if !has_openssl() {
            return;
        }
        let secret = unhex(RFC6979_SECRET);
        for (pem, public) in [
            (pem_encode_pkcs8_p256(&secret), p256_public_key(&secret).unwrap().to_vec()),
            (pem_encode_pkcs8_ed25519(&secret), ed25519_public_key(&secret).to_vec()),
        ] {
            let (ok, text) = openssl(&["pkey", "-text", "-noout", "-check"], &pem);
            assert!(ok && text.contains("Key is valid"), "{text}");
            let digits: String = text.chars().filter(|c| c.is_ascii_hexdigit()).collect();
            assert!(digits.contains(&hex_encode(&public)), "{text}");
        }
    }

    fn dn(parts: &[(DnAttribute, &str)]) -> DistinguishedName {
        parts.iter().map(|(attribute, value)| (*attribute, value.to_string())).collect()
    }

    const ACME: [(DnAttribute, &str); 2] =
        [(DnAttribute::Country, "NL"), (DnAttribute::Organization, "Acme Corp")];

    fn constrained_pki(
        permitted: &[DistinguishedName],
        excluded: &[DistinguishedName],
        leaf_dn: &DistinguishedName,
    ) -> (TestPki, Vec<Vec<u8>>) {
        let pki = TestPki::new(CertKey::P256);
        let intermediate_ext = CertSpecExt {
            permitted_directory_names: permitted.to_vec(),
            excluded_directory_names: excluded.to_vec(),
            ..CertSpecExt::default()
        };
        let leaf_ext = CertSpecExt {
            subject_dn: Some(leaf_dn.clone()),
            ..CertSpecExt::default()
        };
        let (root, mid, leaf) = (&pki.root_key, &pki.intermediate_key, &pki.leaf_key);
        let chain = vec![
            mint_x509_v3_ext(&pki.leaf, &leaf_ext, leaf, mid).unwrap(),
            mint_x509_v3_ext(&pki.intermediate, &intermediate_ext, mid, root).unwrap(),
        ];
        (pki, chain)
    }

    #[test]
    fn directory_name_constraints_enforce_permitted_and_excluded_subtrees() {
        use DnAttribute::{CommonName, Country, Organization, OrganizationalUnit};
        let acme = dn(&ACME);
        let labs = dn(&[ACME[0], ACME[1], (OrganizationalUnit, "Labs")]);
        let under = |unit: &str| {
            dn(&[ACME[0], ACME[1], (OrganizationalUnit, unit), (CommonName, "host")])
        };
        let cases: [(&[DistinguishedName], &[DistinguishedName], DistinguishedName, bool); 13] = [
            (&[], &[], dn(&[(CommonName, "any")]), true),
            (std::slice::from_ref(&acme), &[], under("Ops"), true),
            (std::slice::from_ref(&acme), &[], acme.clone(), true),
            // RFC 5280 §7.1: letter case, string type, and extra spaces do not matter.
            (
                std::slice::from_ref(&acme),
                &[],
                dn(&[(Country, "nl"), (Organization, "  ACME \t corp ")]),
                true,
            ),
            (std::slice::from_ref(&acme), &[], dn(&[(Country, "NL")]), false),
            (
                std::slice::from_ref(&acme),
                &[],
                dn(&[(Country, "NL"), (Organization, "Acme Corporation")]),
                false,
            ),
            // The subtree must be a prefix: neither a suffix nor another order matches.
            (std::slice::from_ref(&acme), &[], dn(&[ACME[1], ACME[0]]), false),
            (
                std::slice::from_ref(&acme),
                &[],
                dn(&[(CommonName, "x"), ACME[0], ACME[1]]),
                false,
            ),
            (&[dn(&[(Country, "DE")]), acme.clone()], &[], under("Ops"), true),
            (&[], std::slice::from_ref(&labs), under("Ops"), true),
            (&[], std::slice::from_ref(&labs), under("LABS"), false),
            // Exclusion wins over permission.
            (std::slice::from_ref(&acme), std::slice::from_ref(&labs), under("Labs"), false),
            (std::slice::from_ref(&acme), std::slice::from_ref(&labs), under("Ops"), true),
        ];
        let openssl_dir = has_openssl().then(TempDir::new);
        for (permitted, excluded, leaf_dn, allowed) in cases {
            let (pki, chain) = constrained_pki(permitted, excluded, &leaf_dn);
            let result = pki.verify(&chain, "clarity.test");
            if allowed {
                result.unwrap_or_else(|e| panic!("{leaf_dn:?}: {e}"));
            } else {
                assert_rejected(result, "does not permit the name");
            }
            if let Some(dir) = &openssl_dir {
                let pem = |name: &str, der: &[u8]| dir.write(name, pem_encode_cert(der));
                let root = pem("root.pem", &pki.root.der);
                let mid = pem("mid.pem", &chain[1]);
                let leaf = pem("leaf.pem", &chain[0]);
                let at = NOW.to_string();
                let args =
                    ["verify", "-attime", &at, "-CAfile", &root, "-untrusted", &mid, &leaf];
                let (accepted, output) = openssl(&args, "");
                assert_eq!(accepted, allowed, "OpenSSL disagrees on {leaf_dn:?}: {output}");
            }
        }
    }

    #[test]
    fn directory_name_constraints_cover_intermediates_and_san_names() {
        let permitted = GeneralSubtrees {
            directory: vec![parse_dn(Der::new(&der_dn(&dn(&ACME))).next().unwrap().body).unwrap()],
            ..Default::default()
        };
        let constraints = NameConstraints {
            permitted,
            excluded: GeneralSubtrees::default(),
        };
        let pki = TestPki::new(CertKey::Ed25519);
        let mut cert = X509Cert::parse(&pki.valid_chain()[0]).unwrap();
        assert!(constraints.check(&cert).is_err(), "CN-only subject is outside the subtree");
        cert.subject_dn.clear();
        constraints.check(&cert).expect("an empty subject is not constrained");
        cert.san_directory = constraints.permitted.directory.clone();
        constraints.check(&cert).unwrap();
        cert.san_directory.push(Vec::new());
        assert!(constraints.check(&cert).is_err(), "a directoryName SAN is constrained");

        // Root (constrained) -> Intermediate "Intermediate" -> Leaf inside the subtree.
        let (root_key, mid_key, leaf_key) = (&pki.root_key, &pki.intermediate_key, &pki.leaf_key);
        let root_ext = CertSpecExt {
            permitted_directory_names: vec![dn(&ACME)],
            ..CertSpecExt::default()
        };
        let root_der =
            mint_x509_v3_ext(&spec("Root", "Root", true), &root_ext, root_key, root_key).unwrap();
        let roots = [X509Cert::parse(&root_der).unwrap()];
        let inside = |unit: &str| {
            Some(dn(&[ACME[0], ACME[1], (DnAttribute::OrganizationalUnit, unit)]))
        };
        for (mid_dn, allowed) in [(None, false), (inside("CA"), true)] {
            let mid_ext = CertSpecExt {
                subject_dn: mid_dn.clone(),
                ..CertSpecExt::default()
            };
            let leaf_ext = CertSpecExt {
                subject_dn: inside("Leaf"),
                issuer_dn: mid_dn,
                ..CertSpecExt::default()
            };
            let chain = [
                mint_x509_v3_ext(&pki.leaf, &leaf_ext, leaf_key, mid_key).unwrap(),
                mint_x509_v3_ext(&pki.intermediate, &mid_ext, mid_key, root_key).unwrap(),
            ];
            let result = verify_x509_chain(&chain, &roots, "clarity.test", NOW);
            assert_eq!(result.is_ok(), allowed, "{result:?}");
        }
    }

    #[test]
    fn unevaluated_name_forms_reject_only_certificates_that_use_them() {
        const EMAIL_TAG: u8 = 0x81;
        let mut cert = X509Cert::parse(&TestPki::new(CertKey::Ed25519).valid_chain()[0]).unwrap();
        let constraints = NameConstraints {
            excluded: GeneralSubtrees {
                unevaluated: vec![EMAIL_TAG],
                ..Default::default()
            },
            ..Default::default()
        };
        constraints.check(&cert).unwrap();
        cert.san_other_tags.push(EMAIL_TAG);
        assert!(constraints.check(&cert).is_err());
    }

    #[test]
    fn client_chains_require_client_auth_and_digital_signature() {
        for pki in TestPki::both() {
            let verify = |ext: CertSpecExt| {
                let leaf =
                    mint_x509_v3_ext(&pki.leaf, &ext, &pki.leaf_key, &pki.intermediate_key).unwrap();
                let chain = [leaf, pki.valid_chain().remove(1)];
                verify_x509_client_chain(&chain, std::slice::from_ref(&pki.root), NOW)
            };
            let client = CertSpecExt {
                ext_key_usage: Some(ExtKeyUsage::ClientAuth),
                ..CertSpecExt::default()
            };
            verify(client.clone()).unwrap();
            assert_rejected(verify(CertSpecExt::default()), "not valid for TLS client");
            let key_agreement_only = CertSpecExt {
                key_usage: Some(0x08),
                ..client
            };
            assert_rejected(verify(key_agreement_only), "digital signatures");
        }
    }

    #[test]
    fn sha1_for_cert_id_matches_fips180_vectors() {
        let digest = |input: &[u8]| hex_encode(&sha1_for_cert_id(input));
        assert_eq!(digest(b""), "da39a3ee5e6b4b0d3255bfef95601890afd80709");
        assert_eq!(digest(b"abc"), "a9993e364706816aba3e25717850c26c9cd0d89d");
        assert_eq!(
            digest(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "84983e441c3bd26ebaae4aa1f95129e5e54670f1"
        );
        assert_eq!(digest(&[b'a'; 1_000_000]), "34aa973cd4c4daa4f61eeb2bdbad27316534016f");
    }

    const LEAF_SERIAL: u64 = 0xbeef;

    /// A CA and one leaf it issued, with the leaf's revocation locations.
    struct RevocationPki {
        ca_secret: [u8; 32],
        ca_der: Vec<u8>,
        leaf_der: Vec<u8>,
    }

    impl RevocationPki {
        fn new(ocsp_urls: &[String], crl_urls: &[String]) -> Self {
            let (ca_secret, leaf_secret) = ([61; 32], [62; 32]);
            let ca = CertKey::P256(ca_secret);
            let ext = CertSpecExt {
                aia_ocsp_urls: ocsp_urls.to_vec(),
                crl_dp_urls: crl_urls.to_vec(),
                ..CertSpecExt::default()
            };
            let leaf = CertSpec {
                serial: LEAF_SERIAL,
                ..spec("Leaf", "CA", false)
            };
            Self {
                ca_secret,
                ca_der: mint_x509_v3(&spec("CA", "CA", true), &ca, &ca).unwrap(),
                leaf_der: mint_x509_v3_ext(&leaf, &ext, &CertKey::P256(leaf_secret), &ca).unwrap(),
            }
        }

        fn crl(&self, revoked: &[(u64, i64)]) -> Vec<u8> {
            let spec = CrlSpec {
                this_update_unix: NOW - 60,
                next_update_unix: Some(NOW + 60),
                revoked: revoked.to_vec(),
            };
            mint_x509_crl_p256(&self.ca_der, &self.ca_secret, &spec).unwrap()
        }

        fn ocsp_spec(&self, status: OcspCertStatus) -> OcspResponseSpec {
            OcspResponseSpec {
                leaf_der: self.leaf_der.clone(),
                issuer_der: self.ca_der.clone(),
                responder_der: None,
                status,
                this_update_unix: NOW - 60,
                next_update_unix: Some(NOW + 3600),
                cert_id_hash: CertIdHash::Sha1,
            }
        }

        fn ocsp(&self, status: OcspCertStatus) -> Vec<u8> {
            mint_ocsp_response_p256(&self.ocsp_spec(status), &self.ca_secret).unwrap()
        }

        fn ocsp_status(&self, response: &[u8]) -> Result<RevocationStatus, String> {
            let parse = |der: &[u8]| X509Cert::parse(der).unwrap();
            ocsp_status(response, &parse(&self.leaf_der), &parse(&self.ca_der), NOW)
        }

        fn check(&self, source: &str) -> Result<String, String> {
            let (leaf, ca) = (pem_encode_cert(&self.leaf_der), pem_encode_cert(&self.ca_der));
            check_revocation_at(&leaf, &ca, source, NOW)
        }
    }

    fn assert_good(result: Result<String, String>, method: &str) {
        assert_eq!(
            result.unwrap(),
            format!(
                r#"{{"status":"good","method":"{method}","serialHex":"beef","checkedAtUnix":{NOW}}}"#
            )
        );
    }

    fn assert_error<T: std::fmt::Debug>(result: Result<T, String>, reason: &str) {
        let error = result.expect_err(reason);
        assert!(error.contains(reason), "expected '{reason}', got '{error}'");
    }

    const REVOKED_AT: OcspCertStatus = OcspCertStatus::Revoked { at_unix: NOW - 100 };

    #[test]
    fn inline_crl_reports_good_revoked_and_tampered() {
        let pki = RevocationPki::new(&[], &[]);
        let check = |crl: &[u8]| pki.check(&pem_encode_crl(crl));
        assert_good(check(&pki.crl(&[])), "crl");
        assert_good(check(&pki.crl(&[(1, NOW - 9), (0xbe, NOW - 9)])), "crl");
        let revoked = pki.crl(&[(1, NOW - 9), (LEAF_SERIAL, NOW - 100)]);
        assert_error(check(&revoked), "certificate revoked (crl: serial beef");

        // Change the revoked serial inside the signed list, then the signature itself.
        let mut hidden = revoked.clone();
        let serial = hidden.windows(3).position(|w| w == [0x00, 0xbe, 0xef]).unwrap();
        hidden[serial + 2] ^= 1;
        assert_error(check(&hidden), "signature verification failed");
        let mut bad_signature = pki.crl(&[]);
        *bad_signature.last_mut().unwrap() ^= 1;
        assert_error(check(&bad_signature), "signature verification failed");
        for len in 0..revoked.len() {
            assert!(X509Crl::parse(&revoked[..len]).is_err());
        }
    }

    #[test]
    fn crl_must_be_current_and_signed_by_the_issuing_ca() {
        let pki = RevocationPki::new(&[], &[]);
        let mint = |issuer_der: &[u8], secret: &[u8; 32], this_update, next_update| {
            let spec = CrlSpec {
                this_update_unix: this_update,
                next_update_unix: next_update,
                revoked: Vec::new(),
            };
            pem_encode_crl(&mint_x509_crl_p256(issuer_der, secret, &spec).unwrap())
        };
        let own = |this_update, next_update| {
            pki.check(&mint(&pki.ca_der, &pki.ca_secret, this_update, next_update))
        };
        assert_good(own(NOW, None), "crl");
        assert_good(own(NOW, Some(NOW)), "crl");
        assert_error(own(NOW + 1, None), "not valid before");
        assert_error(own(NOW - 60, Some(NOW - 1)), "stale");

        let other_key = CertKey::P256([63; 32]);
        let other = mint_x509_v3(&spec("Other", "Other", true), &other_key, &other_key).unwrap();
        assert_error(pki.check(&mint(&other, &[63; 32], NOW, None)), "not issued by");
        assert_error(pki.check(&mint(&pki.ca_der, &[63; 32], NOW, None)), "verification failed");

        // A CA whose key usage omits cRLSign.
        let ca = CertKey::P256(pki.ca_secret);
        let ext = CertSpecExt {
            key_usage: Some(KEY_USAGE_KEY_CERT_SIGN),
            ..CertSpecExt::default()
        };
        let no_crl_sign = RevocationPki {
            ca_der: mint_x509_v3_ext(&spec("CA", "CA", true), &ext, &ca, &ca).unwrap(),
            ..RevocationPki::new(&[], &[])
        };
        assert_error(no_crl_sign.check(&pem_encode_crl(&pki.crl(&[]))), "signing CRLs");

        // The leaf must come from the given issuer.
        let error = check_revocation_at(
            &pem_encode_cert(&pki.leaf_der),
            &pem_encode_cert(&other),
            &pem_encode_crl(&pki.crl(&[])),
            NOW,
        );
        assert_error(error, "was not issued by");
    }

    #[test]
    fn crl_scope_limits_which_certificates_are_covered() {
        let url = "http://crl.test/1.crl".to_string();
        let covered = RevocationPki::new(&[], std::slice::from_ref(&url));
        let uncovered = RevocationPki::new(&[], &[]);
        let leaf = |pki: &RevocationPki| X509Cert::parse(&pki.leaf_der).unwrap();
        let ca = X509Cert::parse(&covered.ca_der).unwrap();

        let full_name = der_tlv(0xa0, &der_tlv(GENERAL_NAME_URI, url.as_bytes()));
        let users = [der_tlv(0xa0, &full_name), der_tlv(0x81, &[0xff])].concat();
        let scope = CrlScope::parse(&der_tlv(TAG_SEQUENCE, &users)).unwrap();
        assert!(scope.covers(&leaf(&covered)));
        assert!(!scope.covers(&leaf(&uncovered)), "another distribution point");
        assert!(!scope.covers(&ca), "user certificates only");
        let cas = CrlScope::parse(&der_tlv(TAG_SEQUENCE, &der_tlv(0x82, &[0xff]))).unwrap();
        assert!(cas.covers(&ca) && !cas.covers(&leaf(&covered)));
        let indirect = der_tlv(TAG_SEQUENCE, &der_tlv(0x84, &[0xff]));
        assert_error(CrlScope::parse(&indirect), "not supported");
    }

    #[test]
    fn ocsp_response_reports_status_for_both_cert_id_hashes() {
        let pki = RevocationPki::new(&[], &[]);
        for cert_id_hash in [CertIdHash::Sha1, CertIdHash::Sha256] {
            let status = |status| {
                let spec = OcspResponseSpec {
                    cert_id_hash,
                    ..pki.ocsp_spec(status)
                };
                pki.ocsp_status(&mint_ocsp_response_p256(&spec, &pki.ca_secret).unwrap())
            };
            assert_eq!(status(OcspCertStatus::Good), Ok(RevocationStatus::Good));
            assert_eq!(status(OcspCertStatus::Unknown), Ok(RevocationStatus::Unknown));
            let Ok(RevocationStatus::Revoked(details)) = status(REVOKED_AT) else {
                panic!("expected revoked");
            };
            assert_eq!(details.revoked_at_unix, NOW - 100);
        }
    }

    #[test]
    fn ocsp_rejects_tampered_stale_and_mismatched_responses() {
        let pki = RevocationPki::new(&[], &[]);
        let good = pki.ocsp(OcspCertStatus::Good);
        // Turn a signed `revoked` into `unknown` by editing the status tag.
        let mut tampered = pki.ocsp(REVOKED_AT);
        let status = tampered.windows(3).position(|w| w == [0xa1, 0x11, 0x18]).unwrap();
        tampered[status] = 0x82;
        assert_error(pki.ocsp_status(&tampered), "not signed by an authorized responder");
        let mut bad_signature = good.clone();
        *bad_signature.last_mut().unwrap() ^= 1;
        assert_error(pki.ocsp_status(&bad_signature), "not signed by an authorized responder");
        for len in 0..good.len() {
            assert!(pki.ocsp_status(&good[..len]).is_err());
        }
        assert_error(pki.ocsp_status(&[0x30, 3, 0x0a, 1, 3]), "tryLater");

        let at = |this_update, next_update| {
            let spec = OcspResponseSpec {
                this_update_unix: this_update,
                next_update_unix: next_update,
                ..pki.ocsp_spec(OcspCertStatus::Good)
            };
            pki.ocsp_status(&mint_ocsp_response_p256(&spec, &pki.ca_secret).unwrap())
        };
        let skew = OCSP_CLOCK_SKEW_SECS;
        at(NOW + skew, None).unwrap();
        at(NOW - 999, Some(NOW - skew)).unwrap();
        assert_error(at(NOW + skew + 1, None), "not valid before");
        assert_error(at(NOW - 999, Some(NOW - skew - 1)), "stale");

        // A valid answer about a different certificate from the same CA.
        let ca = CertKey::P256(pki.ca_secret);
        let other_leaf = mint_x509_v3(&spec("Leaf", "CA", false), &ca, &ca).unwrap();
        let spec = OcspResponseSpec {
            leaf_der: other_leaf,
            ..pki.ocsp_spec(OcspCertStatus::Good)
        };
        let response = mint_ocsp_response_p256(&spec, &pki.ca_secret).unwrap();
        assert_error(pki.ocsp_status(&response), "does not cover");
    }

    #[test]
    fn ocsp_accepts_only_authorized_delegated_responders() {
        let pki = RevocationPki::new(&[], &[]);
        let responder_secret = [64; 32];
        let respond = |cert: &CertSpec, purpose, issuer_secret| {
            let ext = CertSpecExt {
                ext_key_usage: Some(purpose),
                ..CertSpecExt::default()
            };
            let (key, issuer) = (CertKey::P256(responder_secret), CertKey::P256(issuer_secret));
            let spec = OcspResponseSpec {
                responder_der: Some(mint_x509_v3_ext(cert, &ext, &key, &issuer).unwrap()),
                ..pki.ocsp_spec(OcspCertStatus::Good)
            };
            pki.ocsp_status(&mint_ocsp_response_p256(&spec, &responder_secret).unwrap())
        };
        let responder = spec("Responder", "CA", false);
        let signing = ExtKeyUsage::OcspSigning;
        assert_eq!(respond(&responder, signing, pki.ca_secret), Ok(RevocationStatus::Good));
        let without_purpose = respond(&responder, ExtKeyUsage::ServerAuth, pki.ca_secret);
        assert_error(without_purpose, "not an OCSP signing certificate");
        assert_error(respond(&responder, signing, [65; 32]), "signature verification failed");
        let expired = CertSpec {
            not_after_unix: NOW - 1,
            ..responder
        };
        assert_error(respond(&expired, signing, pki.ca_secret), "expired");
    }

    #[test]
    fn revocation_sources_are_fetched_over_loopback_http() {
        let pki = RevocationPki::new(&[], &[]);
        let expected_request = build_ocsp_request(&pki.leaf_der, &pki.ca_der).unwrap();
        let ocsp_url = |response: Vec<u8>| {
            let expected = expected_request.clone();
            http_server(1, move |request| {
                assert!(request.head.starts_with("POST /ocsp HTTP/1.1\r\n"));
                assert!(request.head.contains("Content-Type: application/ocsp-request\r\n"));
                assert_eq!(request.body, expected);
                http_response("200 OK", "application/ocsp-response", &response)
            }) + "/ocsp"
        };
        assert_good(pki.check(&ocsp_url(pki.ocsp(OcspCertStatus::Good))), "ocsp");
        let forced = format!("ocsp:{}", ocsp_url(pki.ocsp(OcspCertStatus::Good)));
        assert_good(pki.check(&forced), "ocsp");
        let revoked = pki.check(&ocsp_url(pki.ocsp(REVOKED_AT)));
        assert_error(revoked, "certificate revoked (ocsp: serial beef");
        let unknown = pki.check(&ocsp_url(pki.ocsp(OcspCertStatus::Unknown)));
        assert_error(unknown, "status unknown");

        // A DER CRL in chunked encoding at a `.crl` URL.
        let serve_crl = |crl: Vec<u8>| {
            http_server(1, move |request| {
                assert!(request.head.starts_with("GET /ca.crl HTTP/1.1\r\n"));
                let mut out = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n".to_vec();
                for chunk in crl.chunks(100) {
                    out.extend_from_slice(format!("{:x}\r\n", chunk.len()).as_bytes());
                    out.extend_from_slice(chunk);
                    out.extend_from_slice(b"\r\n");
                }
                out.extend_from_slice(b"0\r\n\r\n");
                out
            }) + "/ca.crl"
        };
        assert_good(pki.check(&serve_crl(pki.crl(&[]))), "crl");
        let revoked = pki.check(&serve_crl(pki.crl(&[(LEAF_SERIAL, NOW - 1)])));
        assert_error(revoked, "certificate revoked (crl");

        // A URL without `.crl` that refuses the OCSP POST but serves a PEM CRL.
        let crl = pem_encode_crl(&pki.crl(&[]));
        let url = http_server(2, move |request| {
            if request.head.starts_with("POST") {
                http_response("405 Method Not Allowed", "text/plain", b"")
            } else {
                http_response("200 OK", "text/plain", crl.as_bytes())
            }
        });
        assert_good(pki.check(&url), "crl");

        let junk = http_server(2, |_| http_response("200 OK", "text/html", b"<html>"));
        assert_error(pki.check(&junk), "neither an OCSP response nor a CRL");
        assert_error(pki.check("https://ca.test/ocsp"), "revocation source must be");
    }

    #[test]
    fn blank_source_uses_the_locations_in_the_leaf_certificate() {
        // The responders need the certificate that names them, so they mint from the same keys.
        let ocsp_url = http_server(1, |_| {
            let status = OcspCertStatus::Good;
            http_response("200 OK", "", &RevocationPki::new(&[], &[]).ocsp(status))
        });
        let crl_url = || {
            http_server(1, |_| {
                let crl = RevocationPki::new(&[], &[]).crl(&[(LEAF_SERIAL, NOW - 1)]);
                http_response("200 OK", "application/pkix-crl", &crl)
            }) + "/ca.crl"
        };
        // OCSP comes first, so its `good` answer is final and the CRL is not fetched.
        let pki = RevocationPki::new(&[ocsp_url], &[crl_url()]);
        let leaf = X509Cert::parse(&pki.leaf_der).unwrap();
        assert_eq!((leaf.ocsp_urls.len(), leaf.crl_urls.len()), (1, 1));
        assert_good(pki.check(" \n"), "ocsp");

        // An unavailable responder falls back to the CRL, which revokes the certificate.
        let down = http_server(1, |_| http_response("503 Unavailable", "", b""));
        let pki = RevocationPki::new(&[down], &[crl_url()]);
        assert_error(pki.check(""), "certificate revoked (crl");

        let down = http_server(1, |_| http_response("503 Unavailable", "", b""));
        assert_error(RevocationPki::new(&[down], &[]).check(""), "unavailable");
        assert_error(RevocationPki::new(&[], &[]).check(""), "names no http://");
    }

    #[test]
    fn openssl_accepts_minted_crls_and_ocsp_messages() {
        if !has_openssl() {
            return;
        }
        let pki = RevocationPki::new(&["http://ocsp.test".to_string()], &["http://crl.test/a.crl".to_string()]);
        let dir = TempDir::new();
        let ca = dir.write("ca.pem", pem_encode_cert(&pki.ca_der));
        let leaf = dir.write("leaf.pem", pem_encode_cert(&pki.leaf_der));
        let crl = dir.write("ca.crl", pem_encode_crl(&pki.crl(&[(LEAF_SERIAL, NOW - 9)])));
        let (ok, text) = openssl(&["crl", "-in", &crl, "-CAfile", &ca, "-noout", "-text"], "");
        assert!(ok && text.contains("verify OK") && text.contains("BEEF"), "{text}");
        let (_, text) = openssl(&["x509", "-in", &leaf, "-noout", "-text"], "");
        assert!(text.contains("OCSP - URI:http://ocsp.test"), "{text}");
        assert!(text.contains("URI:http://crl.test/a.crl"), "{text}");

        // OpenSSL builds the same request that we send.
        let request = dir.path("req.der");
        let args = ["ocsp", "-issuer", &ca, "-cert", &leaf, "-no_nonce", "-reqout", &request];
        let (_, text) = openssl(&args, "");
        let ours = build_ocsp_request(&pki.leaf_der, &pki.ca_der).unwrap();
        assert_eq!(std::fs::read(&request).expect(&text), ours);
        let response = dir.write("resp.der", pki.ocsp(REVOKED_AT));
        let at = NOW.to_string();
        let args = [
            "ocsp", "-issuer", &ca, "-cert", &leaf, "-respin", &response, "-CAfile", &ca,
            "-attime", &at, "-no_nonce",
        ];
        let (_, text) = openssl(&args, "");
        assert!(text.contains("Response verify OK") && text.contains("revoked"), "{text}");
    }

    #[test]
    fn checks_revocation_against_a_live_openssl_responder() {
        use std::io::{BufRead, BufReader};
        use std::process::{Command, Stdio};
        if !has_openssl() {
            return;
        }
        let pki = RevocationPki::new(&[], &[]);
        let dir = TempDir::new();
        let ca = dir.write("ca.pem", pem_encode_cert(&pki.ca_der));
        let ca_key = dir.write("ca.key", pem_encode_pkcs8_p256(&pki.ca_secret));
        for (entry, revoked) in [
            ("V\t491231235959Z\t\tBEEF\tunknown\t/CN=Leaf\n", false),
            ("R\t491231235959Z\t260101000000Z,keyCompromise\tBEEF\tunknown\t/CN=Leaf\n", true),
        ] {
            let index = dir.write("index.txt", entry);
            let mut responder = Command::new("openssl")
                .args(["ocsp", "-port", "0", "-nrequest", "1", "-ndays", "1"])
                .args(["-index", &index, "-CA", &ca, "-rsigner", &ca, "-rkey", &ca_key])
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .unwrap();
            let port = BufReader::new(responder.stdout.take().unwrap())
                .lines()
                .map_while(Result::ok)
                .find_map(|line| {
                    let address = line.strip_prefix("ACCEPT ")?.split(' ').next()?;
                    address.rsplit(':').next()?.parse::<u16>().ok()
                })
                .expect("responder reports its port");
            let (leaf, issuer) = (pem_encode_cert(&pki.leaf_der), pem_encode_cert(&pki.ca_der));
            let result = check_revocation_json(&leaf, &issuer, &format!("http://127.0.0.1:{port}/"));
            let _ = responder.kill();
            let _ = responder.wait();
            if revoked {
                assert_error(result, "certificate revoked (ocsp: serial beef, keyCompromise at 2026");
            } else {
                assert!(result.unwrap().contains(r#""status":"good","method":"ocsp""#));
            }
        }
    }
}
