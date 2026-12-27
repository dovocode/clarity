//! Clarity Native & WebAssembly Code Generation Backends.
//!
//! Zero external Cargo dependencies, `#![forbid(unsafe_code)]`:
//! - `x86_64`: Direct Linux x86_64 machine code emitter from Clarity SSA MIR
//! - `elf`: Direct ELF64 static executable emitter with `.note.clarity.proof` section
//! - `wasm`: Direct WebAssembly 1.0 binary emitter with `"clarity.proof"` custom section

pub mod aarch64;
pub mod elf;
pub mod pe;
pub mod wasm;
pub mod x86_64;
