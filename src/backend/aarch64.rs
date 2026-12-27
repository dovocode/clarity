//! Direct zero-dependency AArch64 (ARM64) machine code backend, Linux AArch64 ELF64,
//! and macOS Apple Silicon ARM64 Mach-O executable emitters with embedded proof certificates.
//!
//! `IrInst::CCall` binds shared-library symbols through a GOT filled by the platform loader.
//! `IrInst::HostStdCall` talks to a lazily spawned `clarity __native-rt` (see `crate::native_rt`).

use super::x86_64::{CImport, NativeTarget, RuntimeNeeds};
use std::collections::{BTreeMap, HashMap};

use crate::ir::{
    BlockId, CAbiType, CMemWidth, FuncId, HostValKind, IrBinOp, IrFunction, IrInst, IrProgram,
    IrTerminator, IrType, IrUnaryOp, SlotId, VReg, c_struct_layout, resolve_c_arg_types,
    resolve_c_ret_type,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64Os {
    Linux,
    MacOs,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Aarch64Fixup {
    pub code_offset: usize,
    pub target_offset: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Aarch64CodegenStats {
    pub functions: usize,
    pub instructions: usize,
    pub bytes: usize,
}

#[derive(Debug, Clone)]
pub struct CompiledAarch64 {
    pub os: Aarch64Os,
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub entry_offset: usize,
    pub code_fixups: Vec<Aarch64Fixup>,
    pub rodata_fixups: Vec<Aarch64Fixup>,
    pub c_imports: Vec<CImport>,
    /// `ADRP` + `LDR` pairs; `target_offset` is the byte offset of the import's GOT slot.
    pub got_fixups: Vec<Aarch64Fixup>,
    /// `ADRP` + `ADD` pairs addressing the heap registers saved after the GOT for C callbacks.
    pub cb_state_fixups: Vec<Aarch64Fixup>,
    pub stats: Aarch64CodegenStats,
}

impl CompiledAarch64 {
    fn cb_state_bytes(&self) -> usize {
        if self.cb_state_fixups.is_empty() {
            0
        } else {
            8 * HEAP_REGISTERS.len()
        }
    }
    fn needs_data_segment(&self) -> bool {
        !self.c_imports.is_empty() || self.cb_state_bytes() > 0
    }
}

// Register indices (0..=30 are X0..X30, 31 is SP or XZR depending on instruction)
const X0: u32 = 0;
const X1: u32 = 1;
const X2: u32 = 2;
const X3: u32 = 3;
const X4: u32 = 4;
const X5: u32 = 5;
const X6: u32 = 6;
const X7: u32 = 7;
const X8: u32 = 8;
const X9: u32 = 9;
const X10: u32 = 10;
const X11: u32 = 11;
const X12: u32 = 12;
const X13: u32 = 13;
const X14: u32 = 14;
const X15: u32 = 15;
const X16: u32 = 16;
const X17: u32 = 17;
const X19: u32 = 19;
const X20: u32 = 20;
const X21: u32 = 21;
const X22: u32 = 22;
const X23: u32 = 23;
const X24: u32 = 24;
const X25: u32 = 25;
const X26: u32 = 26; // direct-mapped recursion cache pointer
const X27: u32 = 27; // bump heap pointer
const X28: u32 = 28; // bump heap limit
const HEAP_REGISTERS: [u32; 3] = [X26, X27, X28];
const FP: u32 = 29;
const LR: u32 = 30;
const SP: u32 = 31;
const XZR: u32 = 31;

// AArch64 condition codes
const CC_EQ: u32 = 0x0;
const CC_NE: u32 = 0x1;
const CC_CS: u32 = 0x2; // unsigned >=
const CC_CC: u32 = 0x3; // unsigned <
const CC_MI: u32 = 4;
const CC_LS: u32 = 9;
const CC_HI: u32 = 0x8; // unsigned >
const CC_GE: u32 = 0xA; // signed >=
const CC_LT: u32 = 0xB; // signed <
const CC_GT: u32 = 0xC; // signed >
const CC_LE: u32 = 0xD; // signed <=

#[derive(Clone, Copy)]
enum BranchPatchKind {
    B,
    Bl,
    BCond(u32),
    Cbz(u32),
    Cbnz(u32),
}

struct Aarch64Asm {
    code: Vec<u8>,
    labels: Vec<Option<usize>>,
    patches: Vec<(usize, usize, BranchPatchKind)>,
    code_fixups: Vec<Aarch64Fixup>,
    rodata_fixups: Vec<Aarch64Fixup>,
    c_imports: Vec<CImport>,
    got_fixups: Vec<Aarch64Fixup>,
    cb_state_fixups: Vec<Aarch64Fixup>,
    label_fixups: Vec<(usize, usize)>,
    c_callbacks: Vec<CCallback>,
    func_labels: HashMap<FuncId, usize>,
    func_ptr_fixups: Vec<(usize, FuncId)>,
    reciprocals: BTreeMap<u64, u32>,
    mod_divisors: BTreeMap<u64, u32>,
}

impl Aarch64Asm {
    fn new() -> Self {
        Self {
            code: Vec::new(),
            labels: Vec::new(),
            patches: Vec::new(),
            code_fixups: Vec::new(),
            rodata_fixups: Vec::new(),
            c_imports: Vec::new(),
            got_fixups: Vec::new(),
            cb_state_fixups: Vec::new(),
            label_fixups: Vec::new(),
            c_callbacks: Vec::new(),
            func_labels: HashMap::new(),
            func_ptr_fixups: Vec::new(),
            reciprocals: BTreeMap::new(),
            mod_divisors: BTreeMap::new(),
        }
    }

    fn pos(&self) -> usize {
        self.code.len()
    }

    fn align_loop(&mut self) {
        while self.pos() % 16 != 0 {
            self.emit(0xd503_201f);
        }
    }

    fn emit(&mut self, word: u32) {
        self.code.extend_from_slice(&word.to_le_bytes());
    }

    fn label(&mut self) -> usize {
        let id = self.labels.len();
        self.labels.push(None);
        id
    }

    fn bind(&mut self, id: usize) {
        self.labels[id] = Some(self.pos());
    }

    // Arithmetic & logic
    fn add_rr(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x8B00_0000 | (rm << 16) | (rn << 5) | rd);
    }

    fn sub_rr(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0xCB00_0000 | (rm << 16) | (rn << 5) | rd);
    }

    fn add_imm(&mut self, rd: u32, rn: u32, imm: u32) {
        debug_assert!(imm < 4096);
        self.emit(0x9100_0000 | ((imm & 0xFFF) << 10) | (rn << 5) | rd);
    }

    fn sub_imm(&mut self, rd: u32, rn: u32, imm: u32) {
        debug_assert!(imm < 4096);
        self.emit(0xD100_0000 | ((imm & 0xFFF) << 10) | (rn << 5) | rd);
    }

    fn add_imm_lsl12(&mut self, rd: u32, rn: u32, imm12: u32) {
        debug_assert!(imm12 < 4096);
        self.emit(0x9140_0000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd);
    }

    fn sub_imm_lsl12(&mut self, rd: u32, rn: u32, imm12: u32) {
        debug_assert!(imm12 < 4096);
        self.emit(0xD140_0000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd);
    }

    fn add_sp(&mut self, bytes: u32) {
        let lo = bytes & 0xFFF;
        let hi = (bytes >> 12) & 0xFFF;
        if hi != 0 {
            self.add_imm_lsl12(SP, SP, hi);
        }
        if lo != 0 {
            self.add_imm(SP, SP, lo);
        }
    }

    fn sub_sp(&mut self, bytes: u32) {
        let lo = bytes & 0xFFF;
        let hi = (bytes >> 12) & 0xFFF;
        if hi != 0 {
            self.sub_imm_lsl12(SP, SP, hi);
        }
        if lo != 0 {
            self.sub_imm(SP, SP, lo);
        }
    }

    fn mul_rr(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9B00_7C00 | (rm << 16) | (rn << 5) | rd);
    }

    fn msub(&mut self, rd: u32, rn: u32, rm: u32, ra: u32) {
        self.emit(0x9B00_8000 | (rm << 16) | (ra << 10) | (rn << 5) | rd);
    }

    fn sdiv(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_0C00 | (rm << 16) | (rn << 5) | rd);
    }

    fn udiv(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_0800 | (rm << 16) | (rn << 5) | rd);
    }

    fn and_rr(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x8A00_0000 | (rm << 16) | (rn << 5) | rd);
    }

    fn orr_rr(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0xAA00_0000 | (rm << 16) | (rn << 5) | rd);
    }

    fn lslv(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_2000 | (rm << 16) | (rn << 5) | rd);
    }

    fn lsrv(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_2400 | (rm << 16) | (rn << 5) | rd);
    }

    fn mov_rr(&mut self, rd: u32, rm: u32) {
        if rd == SP || rm == SP {
            self.add_imm(rd, rm, 0);
        } else if rd != rm {
            self.emit(0xAA00_03E0 | (rm << 16) | rd);
        }
    }

    fn cmp_rr(&mut self, rn: u32, rm: u32) {
        self.emit(0xEB00_001F | (rm << 16) | (rn << 5));
    }

    fn cmp_imm(&mut self, rn: u32, imm: u32) {
        debug_assert!(imm < 4096);
        self.emit(0xF100_001F | ((imm & 0xFFF) << 10) | (rn << 5));
    }

    fn cset(&mut self, rd: u32, cc: u32) {
        self.emit(0x9A9F_07E0 | (((cc ^ 1) & 0xF) << 12) | rd);
    }

    fn csel(&mut self, rd: u32, rn: u32, rm: u32, cc: u32) {
        self.emit(0x9A80_0000 | (rm << 16) | ((cc & 0xF) << 12) | (rn << 5) | rd);
    }

    fn movz(&mut self, rd: u32, imm16: u16, hw: u32) {
        self.emit(0xD280_0000 | ((hw & 3) << 21) | (u32::from(imm16) << 5) | rd);
    }

    fn movk(&mut self, rd: u32, imm16: u16, hw: u32) {
        self.emit(0xF280_0000 | ((hw & 3) << 21) | (u32::from(imm16) << 5) | rd);
    }

    fn mov_imm64(&mut self, rd: u32, val: u64) {
        let h0 = (val & 0xFFFF) as u16;
        let h1 = ((val >> 16) & 0xFFFF) as u16;
        let h2 = ((val >> 32) & 0xFFFF) as u16;
        let h3 = ((val >> 48) & 0xFFFF) as u16;
        self.movz(rd, h0, 0);
        if h1 != 0 {
            self.movk(rd, h1, 1);
        }
        if h2 != 0 {
            self.movk(rd, h2, 2);
        }
        if h3 != 0 {
            self.movk(rd, h3, 3);
        }
    }

    fn mov_rodata_addr(&mut self, rd: u32, rodata_offset: usize) {
        let code_offset = self.pos();
        // Patched to 100% PIE/ASLR-safe ADRP + ADD PC-relative pair at image emit time.
        self.emit(0x9000_0000 | rd);
        self.add_imm(rd, rd, 0);
        self.rodata_fixups.push(Aarch64Fixup {
            code_offset,
            target_offset: rodata_offset,
        });
    }

    fn mov_func_addr(&mut self, rd: u32, func: FuncId) {
        let code_offset = self.pos();
        // Patched to 100% PIE/ASLR-safe ADRP + ADD PC-relative pair at image emit time.
        self.emit(0x9000_0000 | rd);
        self.add_imm(rd, rd, 0);
        self.func_ptr_fixups.push((code_offset, func));
    }

    fn load_c_import(&mut self, rd: u32, library: &str, symbol: &str) {
        let known = self
            .c_imports
            .iter()
            .position(|c| c.library == library && c.symbol == symbol);
        let index = known.unwrap_or_else(|| {
            self.c_imports.push(CImport {
                library: library.to_string(),
                symbol: symbol.to_string(),
            });
            self.c_imports.len() - 1
        });
        // Patched to ADRP + LDR of the import's GOT slot at image emit time.
        let code_offset = self.pos();
        self.emit(0x9000_0000 | rd);
        self.ldr(rd, rd, 0);
        self.got_fixups.push(Aarch64Fixup {
            code_offset,
            target_offset: index * 8,
        });
    }

    // Memory access
    fn ldr(&mut self, rt: u32, rn: u32, byte_offset: u32) {
        debug_assert!(byte_offset.is_multiple_of(8) && byte_offset / 8 < 4096);
        self.emit(0xF940_0000 | (((byte_offset / 8) & 0xFFF) << 10) | (rn << 5) | rt);
    }

    fn str(&mut self, rt: u32, rn: u32, byte_offset: u32) {
        debug_assert!(byte_offset.is_multiple_of(8) && byte_offset / 8 < 4096);
        self.emit(0xF900_0000 | (((byte_offset / 8) & 0xFFF) << 10) | (rn << 5) | rt);
    }

    fn ldrw(&mut self, rt: u32, rn: u32, byte_offset: u32) {
        debug_assert!(byte_offset.is_multiple_of(4) && byte_offset / 4 < 4096);
        self.emit(0xB940_0000 | (((byte_offset / 4) & 0xFFF) << 10) | (rn << 5) | rt);
    }

    fn ldrsw(&mut self, rt: u32, rn: u32, byte_offset: u32) {
        debug_assert!(byte_offset.is_multiple_of(4) && byte_offset / 4 < 4096);
        self.emit(0xB980_0000 | (((byte_offset / 4) & 0xFFF) << 10) | (rn << 5) | rt);
    }

    fn ldrb(&mut self, rt: u32, rn: u32, byte_offset: u32) {
        debug_assert!(byte_offset < 4096);
        self.emit(0x3940_0000 | ((byte_offset & 0xFFF) << 10) | (rn << 5) | rt);
    }

    fn strb(&mut self, rt: u32, rn: u32, byte_offset: u32) {
        debug_assert!(byte_offset < 4096);
        self.emit(0x3900_0000 | ((byte_offset & 0xFFF) << 10) | (rn << 5) | rt);
    }

    fn strh(&mut self, rt: u32, rn: u32, byte_offset: u32) {
        debug_assert!(byte_offset.is_multiple_of(2) && byte_offset / 2 < 4096);
        self.emit(0x7900_0000 | (((byte_offset / 2) & 0xFFF) << 10) | (rn << 5) | rt);
    }

    fn strw(&mut self, rt: u32, rn: u32, byte_offset: u32) {
        debug_assert!(byte_offset.is_multiple_of(4) && byte_offset / 4 < 4096);
        self.emit(0xB900_0000 | (((byte_offset / 4) & 0xFFF) << 10) | (rn << 5) | rt);
    }

    fn stp_pre(&mut self, rt1: u32, rt2: u32, rn: u32, byte_offset: i32) {
        debug_assert!(byte_offset % 8 == 0 && (-512..=504).contains(&byte_offset));
        let imm7 = ((byte_offset / 8) as u32) & 0x7F;
        self.emit(0xA980_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1);
    }

    fn ldp_post(&mut self, rt1: u32, rt2: u32, rn: u32, byte_offset: i32) {
        debug_assert!(byte_offset % 8 == 0 && (-512..=504).contains(&byte_offset));
        let imm7 = ((byte_offset / 8) as u32) & 0x7F;
        self.emit(0xA8C0_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1);
    }

    // Branches & syscalls
    fn b(&mut self, label: usize) {
        let pos = self.pos();
        self.emit(0x1400_0000);
        self.patches.push((pos, label, BranchPatchKind::B));
    }

    fn bl(&mut self, label: usize) {
        let pos = self.pos();
        self.emit(0x9400_0000);
        self.patches.push((pos, label, BranchPatchKind::Bl));
    }

    fn b_cond(&mut self, cc: u32, label: usize) {
        let pos = self.pos();
        self.emit(0x5400_0000 | (cc & 0xF));
        self.patches.push((pos, label, BranchPatchKind::BCond(cc)));
    }

    fn cbz(&mut self, rt: u32, label: usize) {
        let pos = self.pos();
        self.emit(0xB400_0000 | rt);
        self.patches.push((pos, label, BranchPatchKind::Cbz(rt)));
    }

    fn cbnz(&mut self, rt: u32, label: usize) {
        let pos = self.pos();
        self.emit(0xB500_0000 | rt);
        self.patches.push((pos, label, BranchPatchKind::Cbnz(rt)));
    }

    fn blr(&mut self, rn: u32) {
        self.emit(0xD63F_0000 | (rn << 5));
    }

    fn ret(&mut self) {
        self.emit(0xD65F_03C0);
    }

    fn svc(&mut self, imm16: u16) {
        self.emit(0xD400_0001 | (u32::from(imm16) << 5));
    }

    fn brk(&mut self, imm16: u16) {
        self.emit(0xD420_0000 | (u32::from(imm16) << 5));
    }

    fn syscall(&mut self, os: Aarch64Os, linux_nr: u64, macos_nr: u64) {
        match os {
            Aarch64Os::Linux => {
                self.mov_imm64(X8, linux_nr);
                self.svc(0);
            }
            Aarch64Os::MacOs => {
                self.mov_imm64(X16, macos_nr);
                self.svc(0x80);
            }
        }
    }

    // LR is saved in the prologue. Large offsets must leave every argument
    // and allocated register intact. ADD extended register reads SP as base.
    fn load_sp_slot(&mut self, rt: u32, byte_offset: u32) {
        if byte_offset <= 32760 && byte_offset.is_multiple_of(8) {
            self.ldr(rt, SP, byte_offset);
        } else {
            self.mov_imm64(LR, u64::from(byte_offset));
            self.emit(0x8B20_6000 | (LR << 16) | (SP << 5) | LR);
            self.ldr(rt, LR, 0);
        }
    }

    fn store_sp_slot(&mut self, rt: u32, byte_offset: u32) {
        if byte_offset <= 32760 && byte_offset.is_multiple_of(8) {
            self.str(rt, SP, byte_offset);
        } else {
            self.mov_imm64(LR, u64::from(byte_offset));
            self.emit(0x8B20_6000 | (LR << 16) | (SP << 5) | LR);
            self.str(rt, LR, 0);
        }
    }

    fn load_sp_fslot(&mut self, dt: u32, byte_offset: u32) {
        if byte_offset <= 32760 && byte_offset.is_multiple_of(8) {
            self.emit(0xFD40_0000 | ((byte_offset / 8) << 10) | (SP << 5) | dt);
        } else {
            self.mov_imm64(LR, u64::from(byte_offset));
            self.emit(0x8B20_6000 | (LR << 16) | (SP << 5) | LR);
            self.emit(0xFD40_0000 | (LR << 5) | dt);
        }
    }

    fn store_sp_fslot(&mut self, dt: u32, byte_offset: u32) {
        if byte_offset <= 32760 && byte_offset.is_multiple_of(8) {
            self.emit(0xFD00_0000 | ((byte_offset / 8) << 10) | (SP << 5) | dt);
        } else {
            self.mov_imm64(LR, u64::from(byte_offset));
            self.emit(0x8B20_6000 | (LR << 16) | (SP << 5) | LR);
            self.emit(0xFD00_0000 | (LR << 5) | dt);
        }
    }

    fn fmov_d_x(&mut self, dd: u32, xn: u32) {
        self.emit(0x9E67_0000 | (xn << 5) | dd);
    }

    fn fmov_x_d(&mut self, xd: u32, dn: u32) {
        self.emit(0x9E66_0000 | (dn << 5) | xd);
    }

    fn fmov_d_d(&mut self, dd: u32, dn: u32) {
        if dd != dn {
            self.emit(0x1E60_4000 | (dn << 5) | dd);
        }
    }

    fn fcsel(&mut self, dd: u32, dn: u32, dm: u32, cc: u32) {
        self.emit(0x1E60_0C00 | (dm << 16) | (cc << 12) | (dn << 5) | dd);
    }

    fn load_fp_slot(&mut self, rt: u32, byte_offset: u32) {
        if byte_offset <= 32760 && byte_offset.is_multiple_of(8) {
            self.ldr(rt, FP, byte_offset);
        } else {
            self.mov_imm64(LR, u64::from(byte_offset));
            self.add_rr(LR, FP, LR);
            self.ldr(rt, LR, 0);
        }
    }

    fn resolve(mut self) -> Result<(Vec<u8>, Vec<Aarch64Fixup>, Vec<Aarch64Fixup>), String> {
        for &(pos, label_id, kind) in &self.patches {
            let target =
                self.labels[label_id].ok_or_else(|| format!("unbound AArch64 label {label_id}"))?;
            let diff = target as isize - pos as isize;
            if diff % 4 != 0 {
                return Err("unaligned AArch64 branch target".into());
            }
            let imm = diff / 4;
            let word = match kind {
                BranchPatchKind::B => {
                    if !(-(1 << 25)..(1 << 25)).contains(&imm) {
                        return Err("AArch64 B branch out of range".into());
                    }
                    0x1400_0000 | ((imm as u32) & 0x03FF_FFFF)
                }
                BranchPatchKind::Bl => {
                    if !(-(1 << 25)..(1 << 25)).contains(&imm) {
                        return Err("AArch64 BL branch out of range".into());
                    }
                    0x9400_0000 | ((imm as u32) & 0x03FF_FFFF)
                }
                BranchPatchKind::BCond(cc) => {
                    if !(-(1 << 18)..(1 << 18)).contains(&imm) {
                        return Err("AArch64 B.cond branch out of range".into());
                    }
                    0x5400_0000 | (((imm as u32) & 0x7FFFF) << 5) | (cc & 0xF)
                }
                BranchPatchKind::Cbz(rt) => {
                    if !(-(1 << 18)..(1 << 18)).contains(&imm) {
                        return Err("AArch64 CBZ branch out of range".into());
                    }
                    0xB400_0000 | (((imm as u32) & 0x7FFFF) << 5) | rt
                }
                BranchPatchKind::Cbnz(rt) => {
                    if !(-(1 << 18)..(1 << 18)).contains(&imm) {
                        return Err("AArch64 CBNZ branch out of range".into());
                    }
                    0xB500_0000 | (((imm as u32) & 0x7FFFF) << 5) | rt
                }
            };
            self.code[pos..pos + 4].copy_from_slice(&word.to_le_bytes());
        }
        for &(code_offset, label) in &self.label_fixups {
            let target_offset =
                self.labels[label].ok_or_else(|| format!("unbound AArch64 label {label}"))?;
            self.code_fixups.push(Aarch64Fixup {
                code_offset,
                target_offset,
            });
        }
        for &(code_offset, func_id) in &self.func_ptr_fixups {
            let label = *self
                .func_labels
                .get(&func_id)
                .ok_or_else(|| format!("unknown capability function {func_id:?}"))?;
            let target_offset = self.labels[label]
                .ok_or_else(|| format!("unbound capability function {func_id:?}"))?;
            self.code_fixups.push(Aarch64Fixup {
                code_offset,
                target_offset,
            });
        }
        Ok((self.code, self.code_fixups, self.rodata_fixups))
    }
}

struct RuntimeLabels {
    alloc: usize,
    copy: usize,
    print: usize,
    str_eq: usize,
    str_contains: usize,
    str_concat: usize,
    print_int: usize,
    print_float: usize,
    int_to_str: usize,
    percent: usize,
    list_new: usize,
    list_append: usize,
    product: usize,
    prefix: usize,
    list_sum: [usize; 3],
    maps: [usize; 2],
    float_to_str: usize,
    list_take: usize,
    file_read: usize,
    file_write: usize,
    clock_ms: usize,
    serve_http: usize,
    str_to_cstr: usize,
    cstr_to_str: usize,
    host_call: usize,
}

fn push_string(rodata: &mut Vec<u8>, s: &str) -> usize {
    let off = rodata.len();
    rodata.extend_from_slice(&(s.len() as u64).to_le_bytes());
    rodata.extend_from_slice(s.as_bytes());
    while !rodata.len().is_multiple_of(8) {
        rodata.push(0);
    }
    off
}

fn can_reclaim_arena(f: &IrFunction, uses: &[usize]) -> bool {
    if !matches!(
        f.return_type,
        IrType::Int | IrType::Float | IrType::Bool | IrType::Void
    ) {
        return false;
    }
    // Check for back-edges (loops) so looping functions do not delay reclamation.
    for (idx, b) in f.blocks.iter().enumerate() {
        let succs = match b.term {
            IrTerminator::Jump(n) => vec![n],
            IrTerminator::Branch {
                then_bb, else_bb, ..
            } => vec![then_bb, else_bb],
            IrTerminator::Return(_) | IrTerminator::Trap(_) => Vec::new(),
        };
        for s in succs {
            if let Some(pos) = f.blocks.iter().position(|x| x.id == s)
                && pos <= idx
            {
                return false;
            }
        }
    }
    let mut allocates = false;
    for b in &f.blocks {
        for (i, inst) in b.insts.iter().enumerate() {
            if super::x86_64::fused_print_int(&b.insts[i..], uses).is_some()
                || super::x86_64::fused_print_float(&b.insts[i..], uses).is_some()
            {
                continue;
            }
            match inst {
                IrInst::AllocRecord { .. }
                | IrInst::ListNew { .. }
                | IrInst::IntToStr { .. }
                | IrInst::FloatToStr { .. }
                | IrInst::StrConcat { .. }
                | IrInst::FileRead { .. }
                | IrInst::AllocCap { .. }
                | IrInst::ListTake { .. } => allocates = true,
                IrInst::ListAppend { .. }
                | IrInst::ListSet { .. }
                | IrInst::MapSet { .. }
                | IrInst::CallCap { .. }
                | IrInst::CCall { .. }
                | IrInst::CCallbackPtr { .. }
                | IrInst::CMemWrite { .. }
                | IrInst::CReadCStr { .. }
                | IrInst::HostStdCall { .. } => return false,
                IrInst::Call { dst, args, .. } => {
                    if let Some(d) = dst
                        && let Some(&ty) = f.vreg_types.get(d.0 as usize)
                        && !matches!(
                            ty,
                            IrType::Int | IrType::Float | IrType::Bool | IrType::Void
                        )
                    {
                        return false;
                    }
                    for &a in args {
                        if let Some(&ty) = f.vreg_types.get(a.0 as usize)
                            && !matches!(ty, IrType::Int | IrType::Float | IrType::Bool)
                        {
                            return false;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    allocates
}

fn aarch64_inst_operands(inst: &IrInst, mut visit: impl FnMut(VReg)) {
    use IrInst::*;
    match inst {
        ConstInt { .. }
        | ConstFloat { .. }
        | ConstBool { .. }
        | ConstStr { .. }
        | LoadSlot { .. }
        | ClockMs { .. }
        | CCallbackPtr { .. }
        | Nop => {}
        Copy { src, .. }
        | BitcastFloatToInt { src, .. }
        | BitcastIntToFloat { src, .. }
        | StoreSlot { val: src, .. }
        | UnaryOp { src, .. }
        | AssertNonZero { val: src, .. }
        | IntToStr { val: src, .. }
        | FloatToStr { val: src, .. }
        | BoolToStr { val: src, .. }
        | Print { val: src }
        | FileRead { path: src, .. }
        | LoadField { ptr: src, .. }
        | ListLen { list: src, .. }
        | ListSum { list: src, .. }
        | CMemRead { ptr: src, .. }
        | CReadCStr { ptr: src, .. } => visit(*src),
        CMemWrite { ptr, val, .. } => {
            visit(*ptr);
            visit(*val);
        }
        Select {
            cond,
            then_val,
            else_val,
            ..
        } => {
            visit(*cond);
            visit(*then_val);
            visit(*else_val);
        }
        BinOp { lhs, rhs, .. }
        | PercentRound {
            val: lhs,
            rate: rhs,
            ..
        }
        | ModLinearSum {
            init: lhs,
            steps: rhs,
            ..
        }
        | AssertInBounds {
            list: lhs,
            idx: rhs,
            ..
        }
        | StrConcat { lhs, rhs, .. }
        | StrContains {
            haystack: lhs,
            needle: rhs,
            ..
        }
        | FileWrite {
            path: lhs,
            content: rhs,
        }
        | TcpServeHttpOnce {
            port: lhs,
            body: rhs,
            ..
        }
        | ListAppend {
            list: lhs,
            val: rhs,
        }
        | ListGet {
            list: lhs,
            idx: rhs,
            ..
        }
        | ListTake {
            list: lhs,
            count: rhs,
            ..
        }
        | MapHas {
            map: lhs, key: rhs, ..
        }
        | MapRemove {
            map: lhs, key: rhs, ..
        } => {
            visit(*lhs);
            visit(*rhs);
        }
        MapNew { .. } => {}
        MapLen { map, .. } => visit(*map),
        Clamp { val, low, high, .. }
        | ListSet {
            list: val,
            idx: low,
            val: high,
        }
        | ListDot {
            lhs: val,
            rhs: low,
            len: high,
            ..
        }
        | MapSet {
            map: val,
            key: low,
            val: high,
            ..
        }
        | MapGetOrDefault {
            map: val,
            key: low,
            default: high,
            ..
        } => {
            visit(*val);
            visit(*low);
            visit(*high);
        }
        ListWeightedSum { terms, len, .. } => {
            for &(list, _) in terms {
                visit(list);
            }
            visit(*len);
        }
        MatMulSum {
            a,
            b,
            rows,
            inner,
            cols,
            ..
        } => {
            visit(*a);
            visit(*b);
            visit(*rows);
            visit(*inner);
            visit(*cols);
        }
        SimdFloatBatch {
            chains,
            steps,
            inputs,
            ..
        } => {
            visit(*chains);
            visit(*steps);
            for &v in inputs {
                visit(v);
            }
        }
        CoupledModSum { steps, lanes, .. } => {
            visit(*steps);
            for lane in lanes {
                visit(lane.init);
            }
        }
        ListGetOrDefault {
            list, idx, default, ..
        } => {
            visit(*list);
            visit(*idx);
            visit(*default);
        }
        AllocRecord { fields, .. }
        | ListNew { elems: fields, .. }
        | Call { args: fields, .. }
        | CCall { args: fields, .. }
        | HostStdCall { args: fields, .. } => {
            for &v in fields {
                visit(v);
            }
        }
        AllocCap { methods, .. } => {
            for (_, env) in methods {
                for &v in env {
                    visit(v);
                }
            }
        }
        CallCap { cap, args, .. } => {
            visit(*cap);
            for &v in args {
                visit(v);
            }
        }
    }
}

// Pure single-integer functions with >1 self-call in a basic block benefit from a
// per-call direct-mapped stack memo table without changing observable behavior.
fn branching_recursion(f: &IrFunction) -> bool {
    use IrInst::*;
    if !(1..=3).contains(&f.params.len())
        || f.params.iter().any(|(_, ty)| *ty != IrType::Int)
        || f.return_type != IrType::Int
    {
        return false;
    }
    let mut branching = false;
    for block in &f.blocks {
        let mut self_calls = 0usize;
        for inst in &block.insts {
            match inst {
                Call { func, args, .. } if *func == f.id && args.len() == f.params.len() => {
                    self_calls += 1
                }
                ConstInt { .. }
                | ConstBool { .. }
                | Copy { .. }
                | LoadSlot { .. }
                | StoreSlot { .. }
                | UnaryOp { .. }
                | Clamp { .. }
                | Nop
                | AssertNonZero { .. } => {}
                BinOp { lhs, .. }
                    if f.vreg_types.get(lhs.0 as usize).copied() != Some(IrType::Str) => {}
                _ => return false,
            }
        }
        branching |= self_calls > 1;
    }
    branching
}

#[derive(Clone, Copy)]
enum BoundSource {
    VReg(VReg),
    Const(i64),
}

struct CountedLoop {
    acc: SlotId,
    counter: SlotId,
    bound: BoundSource,
    inclusive: bool,
    update: [i64; 3],
}

fn affine_loop(
    f: &IrFunction,
    index: usize,
    total_uses: &[usize],
    consts: &HashMap<VReg, i64>,
) -> Option<CountedLoop> {
    use IrInst::*;
    let head = &f.blocks[index];
    let IrTerminator::Branch { cond, then_bb, .. } = head.term else {
        return None;
    };
    let (dst, counter, op, lhs, rhs, bound) = match head.insts.as_slice() {
        [
            LoadSlot { dst, slot: counter },
            BinOp {
                dst: test,
                op,
                lhs,
                rhs,
            },
        ] if *test == cond => {
            let b = if let Some(&c) = consts.get(rhs) {
                BoundSource::Const(c)
            } else if f.param_vregs.contains(rhs) {
                BoundSource::VReg(*rhs)
            } else {
                return None;
            };
            (*dst, *counter, *op, *lhs, *rhs, b)
        }
        [
            LoadSlot { dst, slot: counter },
            ConstInt {
                dst: c_dst,
                value: c_val,
            },
            BinOp {
                dst: test,
                op,
                lhs,
                rhs,
            },
        ] if *test == cond && *rhs == *c_dst && total_uses[c_dst.0 as usize] == 1 => {
            (*dst, *counter, *op, *lhs, *rhs, BoundSource::Const(*c_val))
        }
        _ => return None,
    };
    let body = f.blocks.get(index + 1)?;
    if dst != lhs
        || !matches!(op, IrBinOp::Lt | IrBinOp::Lte)
        || body.id != then_bb
        || total_uses[dst.0 as usize] != 1
        || total_uses[cond.0 as usize] != 1
    {
        return None;
    }
    let stored_slots: Vec<SlotId> = body
        .insts
        .iter()
        .filter_map(|inst| match inst {
            StoreSlot { slot, .. } => Some(*slot),
            _ => None,
        })
        .collect();
    if stored_slots.len() != 2 || stored_slots[0] == stored_slots[1] {
        return None;
    }
    let acc = if stored_slots[0] == counter {
        stored_slots[1]
    } else if stored_slots[1] == counter {
        stored_slots[0]
    } else {
        return None;
    };
    if f.slots.get(acc.0 as usize)?.1 != IrType::Int
        || f.slots.get(counter.0 as usize)?.1 != IrType::Int
        || f.vreg_types.get(rhs.0 as usize).copied() != Some(IrType::Int)
    {
        return None;
    }
    let n = f.vreg_types.len();
    let mut body_uses = vec![0usize; n];
    let mut values: Vec<Option<[i64; 3]>> = vec![None; n];
    let mut records: BTreeMap<VReg, &[VReg]> = BTreeMap::new();
    let mut acc_update: Option<[i64; 3]> = None;
    let mut counter_inc = false;
    let updates = super::x86_64::affine_body(head, body, counter, total_uses, &mut body_uses)?;
    for inst in updates {
        aarch64_inst_operands(inst, |v| body_uses[v.0 as usize] += 1);
        let value = |v: VReg| -> Option<[i64; 3]> {
            if let Some(&c) = consts.get(&v) {
                Some([0, 0, c])
            } else {
                values[v.0 as usize]
            }
        };
        let expr = match *inst {
            ConstInt { .. } => continue,
            Copy { src, .. } => value(src)?,
            LoadSlot { slot, .. } if slot == counter => {
                if counter_inc {
                    [0, 1, 1]
                } else {
                    [0, 1, 0]
                }
            }
            LoadSlot { slot, .. } if slot == acc => acc_update.unwrap_or([1, 0, 0]),
            AllocRecord { dst, ref fields } => {
                records.insert(dst, fields.as_slice());
                continue;
            }
            LoadField { ptr, field_idx, .. } => {
                value(*records.get(&ptr)?.get(field_idx as usize)?)?
            }
            BinOp { op, lhs, rhs, .. } => {
                let x = value(lhs)?;
                let y = value(rhs)?;
                match op {
                    IrBinOp::Add => [
                        x[0].wrapping_add(y[0]),
                        x[1].wrapping_add(y[1]),
                        x[2].wrapping_add(y[2]),
                    ],
                    IrBinOp::Sub => [
                        x[0].wrapping_sub(y[0]),
                        x[1].wrapping_sub(y[1]),
                        x[2].wrapping_sub(y[2]),
                    ],
                    IrBinOp::Mul if x[0] == 0 && x[1] == 0 => [
                        y[0].wrapping_mul(x[2]),
                        y[1].wrapping_mul(x[2]),
                        y[2].wrapping_mul(x[2]),
                    ],
                    IrBinOp::Mul if y[0] == 0 && y[1] == 0 => [
                        x[0].wrapping_mul(y[2]),
                        x[1].wrapping_mul(y[2]),
                        x[2].wrapping_mul(y[2]),
                    ],
                    _ => return None,
                }
            }
            StoreSlot { slot, val } if slot == acc => {
                acc_update = Some(value(val)?);
                continue;
            }
            StoreSlot { slot, val } if slot == counter && value(val)? == [0, 1, 1] => {
                counter_inc = true;
                continue;
            }
            _ => return None,
        };
        values[inst.dst()?.0 as usize] = Some(expr);
    }
    if !counter_inc {
        return None;
    }
    for v in updates.iter().filter_map(IrInst::dst) {
        if body_uses[v.0 as usize] != total_uses[v.0 as usize] {
            return None;
        }
    }
    Some(CountedLoop {
        acc,
        counter,
        bound,
        inclusive: op == IrBinOp::Lte,
        update: acc_update?,
    })
}

// Emits an outer direct-mapped 64-entry memo table wrapper and leaves the assembler
// positioned at the inner body entry. Returns the `lookup` label for recursive self-calls.
fn emit_recursive_cache(asm: &mut Aarch64Asm, arity: u32) -> usize {
    let lookup = asm.label();
    let miss = asm.label();
    let body = asm.label();
    let clear = asm.label();
    let entries = if arity == 1 { 64 } else { 1024 };
    asm.stp_pre(FP, LR, SP, -16);
    asm.stp_pre(XZR, X26, SP, -16);
    asm.sub_sp(entries * 64);
    asm.mov_rr(X26, SP);
    asm.mov_rr(X9, X26);
    asm.mov_imm64(X10, entries.into());
    asm.bind(clear);
    asm.str(XZR, X9, 32);
    asm.add_imm(X9, X9, 64);
    asm.sub_imm(X10, X10, 1);
    asm.cbnz(X10, clear);
    asm.bl(lookup);
    asm.add_sp(entries * 64);
    asm.ldp_post(XZR, X26, SP, 16);
    asm.ldp_post(FP, LR, SP, 16);
    asm.ret();

    asm.bind(lookup);
    asm.mov_rr(X9, X0);
    for reg in 1..arity {
        asm.mov_imm64(X10, 37);
        asm.mul_rr(X9, X9, X10);
        asm.add_rr(X9, X9, reg);
    }
    asm.mov_imm64(X10, (entries - 1).into());
    asm.and_rr(X9, X9, X10);
    asm.mov_imm64(X10, 6);
    asm.lslv(X9, X9, X10);
    asm.add_rr(X9, X26, X9);
    asm.ldr(X10, X9, 32);
    asm.cbz(X10, miss);
    for reg in 0..arity {
        asm.ldr(X10, X9, reg * 8);
        asm.cmp_rr(X10, reg);
        asm.b_cond(CC_NE, miss);
    }
    asm.ldr(X0, X9, 24);
    asm.ret();

    asm.bind(miss);
    asm.stp_pre(X9, LR, SP, -16);
    asm.stp_pre(X0, X1, SP, -16);
    if arity == 3 {
        asm.stp_pre(X2, XZR, SP, -16);
    }
    asm.bl(body);
    if arity == 3 {
        asm.ldp_post(X13, XZR, SP, 16);
    }
    asm.ldp_post(X11, X12, SP, 16);
    asm.ldp_post(X9, LR, SP, 16);
    for i in 0..arity {
        asm.str(X11 + i, X9, 8 * i);
    }
    asm.str(X0, X9, 24);
    asm.mov_imm64(X10, 1);
    asm.str(X10, X9, 32);
    asm.ret();
    asm.bind(body);
    lookup
}

// Apply powers of the affine transition (a, b, c, stride) for set bits of the trip count.
// Leaves the original loop test intact for empty loops and inclusive i64::MAX bounds.
fn emit_affine_accelerate(
    asm: &mut Aarch64Asm,
    plan: &CountedLoop,
    slot_off: impl Fn(SlotId) -> Home,
    vreg_off: impl Fn(VReg) -> Home,
) {
    let skip = asm.label();
    let bit = asm.label();
    let square = asm.label();
    let done = asm.label();

    // X10 = counter (i), X11 = bound
    asm.load(X10, slot_off(plan.counter));
    match plan.bound {
        BoundSource::VReg(v) => asm.load(X11, vreg_off(v)),
        BoundSource::Const(c) => asm.mov_imm64(X11, c as u64),
    }
    asm.cmp_rr(X10, X11);
    asm.b_cond(if plan.inclusive { CC_GT } else { CC_GE }, skip);
    if plan.inclusive {
        asm.mov_imm64(X12, i64::MAX as u64);
        asm.cmp_rr(X11, X12);
        asm.b_cond(CC_EQ, skip);
        asm.add_imm(X11, X11, 1);
    }
    // X11 = unsigned trip count = bound - i (> 0)
    asm.sub_rr(X11, X11, X10);
    // X9 = acc, X12 = a, X13 = b, X14 = c, X15 = stride, X16 = 1
    asm.load(X9, slot_off(plan.acc));
    let [a, b, c] = plan.update;
    asm.mov_imm64(X12, a as u64);
    asm.mov_imm64(X13, b as u64);
    asm.mov_imm64(X14, c as u64);
    asm.mov_imm64(X15, 1);
    asm.mov_imm64(X16, 1);

    asm.bind(bit);
    asm.and_rr(X1, X11, X16);
    asm.lsrv(X11, X11, X16);
    asm.cbz(X1, square);
    // acc = a*acc + b*i + c; i += stride
    asm.mul_rr(X9, X9, X12);
    asm.mul_rr(X2, X13, X10);
    asm.add_rr(X9, X9, X2);
    asm.add_rr(X9, X9, X14);
    asm.add_rr(X10, X10, X15);

    asm.bind(square);
    asm.cbz(X11, done);
    // Two strides give (a*a, (a+1)*b, (a+1)*c + b*stride, stride*2)
    asm.add_imm(X2, X12, 1);
    asm.mul_rr(X14, X14, X2);
    asm.mul_rr(X3, X13, X15);
    asm.add_rr(X14, X14, X3);
    asm.mul_rr(X12, X12, X12);
    asm.mul_rr(X13, X13, X2);
    asm.add_rr(X15, X15, X15);
    asm.b(bit);

    asm.bind(done);
    asm.store(X9, slot_off(plan.acc));
    asm.store(X10, slot_off(plan.counter));
    asm.bind(skip);
}

// X28 is both the exclusive arena limit and the start of the runtime context.
// The arena never moves. Requests that do not fit go to the collected heap.
const SLABS: u32 = 0;
const STACK_TOP: u32 = 8;
const ARENA_BASE: u32 = 16;
// Present only when the program makes a HostStdCall.
const ENVP: u32 = 24;
const HOST_WFD: u32 = 32; // zero until the coprocessor starts
const HOST_RFD: u32 = 40;
const ARENA_BYTES: u64 = 48 * 1024;
const MAPPED_LIST_CAPACITY: u32 = 256;
const PAGE_BYTES: u64 = 16384;

fn map_pages(a: &mut Aarch64Asm, os: Aarch64Os) {
    a.mov_imm64(X0, 0);
    a.mov_imm64(X2, 3);
    a.mov_imm64(X3, if os == Aarch64Os::Linux { 0x22 } else { 0x1002 });
    a.mov_imm64(X4, u64::MAX);
    a.mov_imm64(X5, 0);
    a.syscall(os, 222, 197);
    let ok = a.label();
    if os == Aarch64Os::Linux {
        a.cmp_imm(X0, 0);
        a.b_cond(CC_GE, ok);
    } else {
        a.b_cond(CC_CC, ok);
    }
    a.brk(1);
    a.bind(ok);
}

// Slabs hold one size class each. Only exact payload addresses in initialized
// cells are roots. Never dereference a candidate taken from arbitrary data.
const NEXT: u32 = 0;
const STRIDE: u32 = 8;
const CURSOR: u32 = 16;
const LIMIT: u32 = 24;
const FREE: u32 = 32;
const HEADER: u32 = 40;
const CELL: u32 = 16;

fn page_length(a: &mut Aarch64Asm, bytes: u32) {
    a.mov_imm64(X9, PAGE_BYTES - 1);
    a.add_rr(X1, bytes, X9);
    a.mov_imm64(X9, !(PAGE_BYTES - 1));
    a.and_rr(X1, X1, X9);
}

fn unmap_list(a: &mut Aarch64Asm, os: Aarch64Os) {
    a.mov_imm64(X9, 8);
    a.mul_rr(X1, X1, X9);
    page_length(a, X1);
    a.syscall(os, 215, 73);
}

fn emit_allocator(a: &mut Aarch64Asm, os: Aarch64Os, heap: usize) {
    a.cbz(X27, heap);
    a.add_imm(X9, X0, 7);
    a.mov_imm64(X10, !7);
    a.and_rr(X9, X9, X10);
    a.add_rr(X10, X27, X9);
    a.cmp_rr(X10, X28);
    a.b_cond(CC_HI, heap);
    a.mov_rr(X0, X27);
    a.mov_rr(X27, X10);
    a.ret();

    a.bind(heap);
    let class = a.label();
    let search = a.label();
    let check = a.label();
    let next = a.label();
    let exhausted = a.label();
    let grow = a.label();
    let reuse = a.label();
    let fresh = a.label();
    let finish = a.label();
    let collect = a.label();
    a.add_imm(X1, X0, CELL);
    a.mov_imm64(X9, 32);
    a.bind(class);
    a.cmp_rr(X9, X1);
    let ready = a.label();
    a.b_cond(CC_CS, ready);
    a.add_rr(X9, X9, X9);
    a.b(class);
    a.bind(ready);
    a.mov_imm64(X10, 0); // already collected?
    a.bind(search);
    a.ldr(X11, X28, SLABS);
    a.mov_imm64(X15, 0); // seen this class?
    a.bind(check);
    a.cbz(X11, exhausted);
    a.ldr(X12, X11, STRIDE);
    a.cmp_rr(X12, X9);
    a.b_cond(CC_NE, next);
    a.mov_imm64(X15, 1);
    a.ldr(X0, X11, FREE);
    a.cbnz(X0, reuse);
    a.ldr(X0, X11, CURSOR);
    a.add_rr(X13, X0, X9);
    a.ldr(X14, X11, LIMIT);
    a.cmp_rr(X14, X13);
    a.b_cond(CC_CS, fresh);
    a.bind(next);
    a.ldr(X11, X11, NEXT);
    a.b(check);
    a.bind(exhausted);
    a.cbz(X15, grow);
    a.cbnz(X10, grow);
    a.stp_pre(X9, LR, SP, -16);
    a.bl(collect);
    a.ldp_post(X9, LR, SP, 16);
    a.mov_imm64(X10, 1);
    a.b(search);

    a.bind(grow);
    a.add_imm(X1, X9, HEADER);
    a.mov_imm64(X12, PAGE_BYTES);
    a.cmp_rr(X1, X12);
    a.csel(X1, X12, X1, CC_CC);
    a.stp_pre(X9, X1, SP, -16);
    map_pages(a, os);
    a.ldp_post(X9, X1, SP, 16);
    a.mov_rr(X11, X0);
    a.ldr(X12, X28, SLABS);
    a.str(X12, X11, NEXT);
    a.str(X11, X28, SLABS);
    a.str(X9, X11, STRIDE);
    a.add_rr(X12, X11, X1);
    a.str(X12, X11, LIMIT);
    a.add_imm(X0, X11, HEADER);
    a.add_rr(X13, X0, X9);
    a.bind(fresh);
    a.str(X13, X11, CURSOR);
    a.str(X9, X0, 8);
    a.b(finish);
    a.bind(reuse);
    a.ldr(X12, X0, CELL);
    a.str(X12, X11, FREE);
    // Reused padding and unused list capacity must not retain old children.
    let clear = a.label();
    a.add_imm(X12, X0, CELL);
    a.add_rr(X13, X0, X9);
    a.bind(clear);
    a.str(XZR, X12, 0);
    a.add_imm(X12, X12, 8);
    a.cmp_rr(X12, X13);
    a.b_cond(CC_CC, clear);
    a.bind(finish);
    a.str(XZR, X0, 0);
    a.add_imm(X0, X0, CELL);
    a.ret();

    a.bind(collect);
    // Materialize the register roots on a shadow stack at this safepoint.
    // Caller-saved homes never span allocations. Saved registers, spills,
    // helper locals and incoming stack arguments lie below STACK_TOP.
    let roots = [(X19, X20), (X21, X22), (X23, X24), (X25, LR)];
    for (l, r) in roots {
        a.stp_pre(l, r, SP, -16);
    }
    let scan = a.label();
    let work = a.label();
    let sweep = a.label();
    // Cell word 0: 0 white, 1 marked, 2 free, or next grey cell.
    // The intrusive work list ends at 1, so cycles need no recursion.
    a.mov_imm64(X19, 1);
    a.mov_rr(X0, SP);
    a.ldr(X1, X28, STACK_TOP);
    a.bl(scan);
    a.ldr(X0, X28, ARENA_BASE);
    a.mov_rr(X1, X27);
    a.bl(scan);
    a.bind(work);
    a.cmp_imm(X19, 1);
    a.b_cond(CC_EQ, sweep);
    // Zero cell size marks a list whose elements live in a separate mapping.
    let mapped = a.label();
    let enqueue = a.label();
    a.ldr(X1, X19, 8);
    a.cbz(X1, mapped);
    a.add_rr(X1, X19, X1);
    a.add_imm(X0, X19, CELL);
    a.b(enqueue);
    a.bind(mapped);
    a.ldr(X0, X19, CELL + 16);
    a.ldr(X1, X19, CELL);
    a.mov_imm64(X9, 8);
    a.mul_rr(X1, X1, X9);
    a.add_rr(X1, X0, X1);
    a.bind(enqueue);
    a.ldr(X2, X19, 0);
    a.mov_imm64(X3, 1);
    a.str(X3, X19, 0);
    a.mov_rr(X19, X2);
    a.bl(scan);
    a.b(work);

    a.bind(sweep);
    let slab = a.label();
    let cell = a.label();
    let advance = a.label();
    let live = a.label();
    let done = a.label();
    a.ldr(X0, X28, SLABS);
    a.bind(slab);
    a.cbz(X0, done);
    a.add_imm(X1, X0, HEADER);
    a.ldr(X2, X0, CURSOR);
    a.ldr(X3, X0, STRIDE);
    a.mov_imm64(X4, 0);
    a.mov_imm64(X5, 2);
    a.bind(cell);
    a.cmp_rr(X1, X2);
    a.b_cond(CC_CS, advance);
    a.ldr(X9, X1, 0);
    a.str(XZR, X1, 0);
    a.cmp_imm(X9, 1);
    a.b_cond(CC_EQ, live);
    let free = a.label();
    a.ldr(X9, X1, 8);
    a.cbnz(X9, free);
    a.str(X3, X1, 8); // restore stride before the cell can be reused
    a.stp_pre(X0, X1, SP, -16);
    a.ldr(X0, X1, CELL + 16);
    a.ldr(X1, X1, CELL + 8);
    unmap_list(a, os);
    a.ldp_post(X0, X1, SP, 16);
    a.bind(free);
    a.str(X5, X1, 0);
    a.str(X4, X1, CELL);
    a.mov_rr(X4, X1);
    a.bind(live);
    a.add_rr(X1, X1, X3);
    a.b(cell);
    a.bind(advance);
    a.str(X4, X0, FREE);
    a.ldr(X0, X0, NEXT);
    a.b(slab);
    a.bind(done);
    for (l, r) in roots.into_iter().rev() {
        a.ldp_post(l, r, SP, 16);
    }
    a.ret();

    a.bind(scan);
    let end = a.label();
    let candidate = a.label();
    let outside = a.label();
    a.cmp_rr(X0, X1);
    a.b_cond(CC_CS, end);
    a.ldr(X2, X0, 0);
    a.add_imm(X0, X0, 8);
    a.cbz(X2, scan);
    a.ldr(X3, X28, SLABS);
    a.bind(candidate);
    a.cbz(X3, scan);
    a.add_imm(X4, X3, HEADER + CELL);
    a.cmp_rr(X2, X4);
    a.b_cond(CC_CC, outside);
    a.ldr(X5, X3, CURSOR);
    a.cmp_rr(X2, X5);
    a.b_cond(CC_CS, outside);
    a.sub_rr(X4, X2, X4);
    a.ldr(X5, X3, STRIDE);
    a.sub_imm(X5, X5, 1);
    a.and_rr(X4, X4, X5);
    a.cbnz(X4, scan);
    a.sub_imm(X2, X2, CELL);
    a.ldr(X4, X2, 0);
    a.cbnz(X4, scan);
    a.str(X19, X2, 0);
    a.mov_rr(X19, X2);
    a.b(scan);
    a.bind(outside);
    a.ldr(X3, X3, NEXT);
    a.b(candidate);
    a.bind(end);
    a.ret();
}

fn print_buffer(a: &mut Aarch64Asm) {
    a.stp_pre(X19, X20, SP, -16);
    a.sub_sp(32);
    a.mov_rr(X19, X0);
    a.mov_imm64(X20, 0);
    a.add_imm(X11, SP, 31);
    a.mov_imm64(X13, 10);
    a.strb(X13, X11, 0);
}

fn emit_float_string(
    a: &mut Aarch64Asm,
    rodata: &mut Vec<u8>,
    alloc: usize,
    digits: usize,
    print: Option<usize>,
) {
    if print.is_some() {
        print_buffer(a);
    }
    let zero = a.label();
    let nan = a.label();
    let inf = a.label();
    let finite = a.label();
    a.emit(0x9240_F809); // AND X9,X0,#0x7fff_ffff_ffff_ffff
    a.cbz(X9, zero);
    a.mov_imm64(X10, f64::INFINITY.to_bits());
    a.cmp_rr(X9, X10);
    a.b_cond(CC_CC, finite);
    a.b_cond(CC_HI, nan);
    a.cmp_imm(X0, 0);
    a.b_cond(CC_GE, inf);
    let neg_inf = a.label();
    for (label, text) in [(neg_inf, "-Inf"), (inf, "Inf"), (nan, "NaN"), (zero, "0")] {
        a.bind(label);
        if let Some(write) = print {
            a.sub_imm(X11, X11, text.len() as u32);
            for (i, c) in text.bytes().enumerate() {
                a.mov_imm64(X13, c as u64);
                a.strb(X13, X11, i as u32);
            }
            a.b(write);
        } else {
            a.mov_rodata_addr(X0, push_string(rodata, text));
            a.ret();
        }
    }
    a.bind(finite);
    if print.is_none() {
        a.stp_pre(FP, LR, SP, -16);
        a.mov_rr(FP, SP);
        a.stp_pre(X19, X20, SP, -16);
        a.mov_rr(X19, X0);
        a.mov_imm64(X0, 32);
        a.bl(alloc);
        a.mov_rr(X20, X0);
        a.add_imm(X11, X20, 32);
    }
    a.mov_imm64(X10, 10);
    a.emit(0x9240_FA69); // magnitude bits from X19
    a.emit(0x9E67_0120); // FMOV D0,X9
    a.mov_imm64(X12, 9e12f64.to_bits());
    a.cmp_rr(X9, X12);
    let scale = a.label();
    a.b_cond(CC_CC, scale);
    a.emit(0x9E78_0009); // FCVTZS X9,D0
    a.b(digits);
    a.bind(scale);
    for (c, op) in [(1e6f64, 0x1E61_0800), (0.5, 0x1E61_2800)] {
        a.mov_imm64(X12, c.to_bits());
        a.emit(0x9E67_0181);
        a.emit(op);
    }
    a.emit(0x9E78_0009);
    a.mov_rr(X14, X11);
    a.mov_imm64(X15, 6);
    let fraction = a.label();
    let write = a.label();
    let skip = a.label();
    a.bind(fraction);
    a.udiv(X12, X9, X10);
    a.msub(X13, X12, X10, X9);
    a.mov_rr(X9, X12);
    a.cbnz(X13, write);
    a.cmp_rr(X11, X14);
    a.b_cond(CC_EQ, skip);
    a.bind(write);
    a.add_imm(X13, X13, 48);
    a.sub_imm(X11, X11, 1);
    a.strb(X13, X11, 0);
    a.bind(skip);
    a.sub_imm(X15, X15, 1);
    a.cbnz(X15, fraction);
    a.cmp_rr(X11, X14);
    a.b_cond(CC_EQ, digits);
    a.sub_imm(X11, X11, 1);
    a.mov_imm64(X13, 46);
    a.strb(X13, X11, 0);
    a.b(digits);
}

fn emit_list_sum(a: &mut Aarch64Asm, mode: usize, prefix: Option<usize>) {
    let float = mode != 0;
    a.ldr(X1, X0, 0);
    a.ldr(X2, X0, 16);
    // ListSet invalidates the mapped list cache. Reduce the suffix and combine it with
    // the cached integer prefix. Float reductions always start at index zero.
    if !float {
        let full = a.label();
        a.sub_imm(X4, X0, 8);
        a.ldr(X4, X4, 0);
        a.cbnz(X4, full);
        a.ldr(X5, X0, 24);
        a.sub_rr(X1, X1, X5);
        a.emit(0x8B05_0C42); // ADD X2,X2,X5,LSL #3
        a.mov_rr(X5, X0);
        a.bind(full);
    }
    if let Some(label) = prefix {
        a.bind(label);
    }
    if mode != 1 {
        for v in 0..4 {
            a.emit(0x6E20_1C00 | (v << 16) | (v << 5) | v);
        } // EOR Vd.16B
        let body = a.label();
        let reduce = a.label();
        a.mov_imm64(X3, !7);
        a.and_rr(X3, X1, X3);
        a.sub_rr(X1, X1, X3);
        a.cbz(X3, reduce);
        a.align_loop();
        a.bind(body);
        a.emit(0xAD41_1C46); // LDP Q6,Q7,[X2,#32]
        a.emit(0xACC2_1444); // LDP Q4,Q5,[X2],#64
        let add = if float { 0x4E60_D400 } else { 0x4EE0_8400 };
        for v in 0..4 {
            a.emit(add | ((v + 4) << 16) | (v << 5) | v);
        }
        a.emit(0xF100_2063); // SUBS X3,X3,#8
        a.b_cond(CC_NE, body);
        a.bind(reduce);
        for (d, m) in [(0, 1), (2, 3), (0, 2)] {
            a.emit(add | (m << 16) | (d << 5) | d);
        }
        a.emit(if float { 0x7E70_D800 } else { 0x5EF1_B800 });
        a.emit(0x9E66_0000);
    } else {
        a.emit(0x6E20_1C00);
    } // EOR V0.16B,V0.16B,V0.16B
    let tail = a.label();
    let done = a.label();
    a.cbz(X1, done);
    a.bind(tail);
    if float {
        a.emit(0xFD40_0044); // LDR D4,[X2]
        a.emit(0x1E64_2800);
    } else {
        a.ldr(X3, X2, 0);
        a.add_rr(X0, X0, X3);
    }
    a.add_imm(X2, X2, 8);
    a.sub_imm(X1, X1, 1);
    a.cbnz(X1, tail);
    a.bind(done);
    if float {
        a.emit(0x9E66_0000);
    } else {
        let ret = a.label();
        a.cbnz(X4, ret);
        a.ldr(X1, X5, 32);
        a.add_rr(X0, X0, X1);
        a.ldr(X1, X5, 0);
        a.str(X1, X5, 24);
        a.str(X0, X5, 32);
        a.bind(ret);
    }
    a.ret();
}

fn emit_runtime(
    asm: &mut Aarch64Asm,
    os: Aarch64Os,
    rodata: &mut Vec<u8>,
    h: &RuntimeNeeds,
) -> RuntimeLabels {
    let rt = RuntimeLabels {
        alloc: asm.label(),
        copy: asm.label(),
        print: asm.label(),
        str_eq: asm.label(),
        str_contains: asm.label(),
        str_concat: asm.label(),
        print_int: asm.label(),
        print_float: asm.label(),
        int_to_str: asm.label(),
        percent: asm.label(),
        list_new: asm.label(),
        list_append: asm.label(),
        maps: [asm.label(), asm.label()],
        product: asm.label(),
        prefix: asm.label(),
        list_sum: [asm.label(), asm.label(), asm.label()],
        float_to_str: asm.label(),
        list_take: asm.label(),
        file_read: asm.label(),
        file_write: asm.label(),
        clock_ms: asm.label(),
        serve_http: asm.label(),
        str_to_cstr: asm.label(),
        cstr_to_str: asm.label(),
        host_call: asm.label(),
    };

    for (i, used) in h.maps.into_iter().enumerate() {
        if used {
            emit_map(asm, rt.maps[i], rt.alloc, i == 1);
        }
    }
    if h.coupled {
        asm.bind(rt.product);
        asm.matrix_product();
    }
    let list_heap = asm.label();
    if h.alloc {
        asm.bind(rt.alloc);
        emit_allocator(asm, os, list_heap);
    }

    if h.copy {
        // rt_copy(dst: X0, src: X1, len: X2)
        asm.bind(rt.copy);
        for width in [32, 8] {
            let bulk = asm.label();
            let remainder = asm.label();
            asm.cmp_imm(X2, width);
            asm.b_cond(CC_CC, remainder);
            asm.bind(bulk);
            if width == 32 {
                asm.emit(0xACC1_0420); // LDP Q0,Q1,[X1],#32
                asm.emit(0xAC81_0400); // STP Q0,Q1,[X0],#32
            } else {
                asm.ldr(X9, X1, 0);
                asm.str(X9, X0, 0);
                asm.add_imm(X0, X0, width);
                asm.add_imm(X1, X1, width);
            }
            asm.sub_imm(X2, X2, width);
            asm.cmp_imm(X2, width);
            asm.b_cond(CC_CS, bulk);
            asm.bind(remainder);
        }
        let copy_loop = asm.label();
        let copy_done = asm.label();
        asm.bind(copy_loop);
        asm.cbz(X2, copy_done);
        asm.ldrb(X9, X1, 0);
        asm.strb(X9, X0, 0);
        asm.add_imm(X0, X0, 1);
        asm.add_imm(X1, X1, 1);
        asm.sub_imm(X2, X2, 1);
        asm.b(copy_loop);
        asm.bind(copy_done);
        asm.ret();
    }
    if h.print_str {
        // rt_print(str_ptr: X0)
        asm.bind(rt.print);
        let nl_off = push_string(rodata, "\n");
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.ldr(X2, X0, 0); // len
        asm.add_imm(X1, X0, 8); // buf
        asm.mov_imm64(X0, 1); // fd = stdout
        asm.syscall(os, 64, 4); // write(1, buf, len)
        asm.mov_imm64(X0, 1);
        asm.mov_rodata_addr(X1, nl_off);
        asm.add_imm(X1, X1, 8);
        asm.mov_imm64(X2, 1);
        asm.syscall(os, 64, 4); // write(1, "\n", 1)
        asm.ldp_post(FP, LR, SP, 16);
        asm.ret();
    }
    if h.str_eq {
        // rt_str_eq(a: X0, b: X1) -> X0 (0 or 1)
        asm.bind(rt.str_eq);
        asm.ldr(X9, X0, 0);
        asm.ldr(X10, X1, 0);
        asm.cmp_rr(X9, X10);
        let neq = asm.label();
        asm.b_cond(CC_NE, neq);
        asm.add_imm(X11, X0, 8);
        asm.add_imm(X12, X1, 8);
        let eq_loop = asm.label();
        let eq_yes = asm.label();
        asm.bind(eq_loop);
        asm.cbz(X9, eq_yes);
        asm.ldrb(X13, X11, 0);
        asm.ldrb(X14, X12, 0);
        asm.cmp_rr(X13, X14);
        asm.b_cond(CC_NE, neq);
        asm.add_imm(X11, X11, 1);
        asm.add_imm(X12, X12, 1);
        asm.sub_imm(X9, X9, 1);
        asm.b(eq_loop);
        asm.bind(eq_yes);
        asm.mov_imm64(X0, 1);
        asm.ret();
        asm.bind(neq);
        asm.mov_imm64(X0, 0);
        asm.ret();
    }
    if h.str_contains {
        // rt_str_contains(haystack: X0, needle: X1) -> X0 (0 or 1)
        asm.bind(rt.str_contains);
        asm.ldr(X9, X0, 0);
        asm.ldr(X10, X1, 0);
        let yes = asm.label();
        let no = asm.label();
        let outer = asm.label();
        let inner = asm.label();
        let next_pos = asm.label();
        asm.cbz(X10, yes);
        asm.cmp_rr(X10, X9);
        asm.b_cond(CC_HI, no);
        asm.sub_rr(X9, X9, X10);
        asm.add_imm(X11, X0, 8);
        asm.add_imm(X12, X1, 8);
        asm.bind(outer);
        asm.mov_rr(X13, X11);
        asm.mov_rr(X14, X12);
        asm.mov_rr(X15, X10);
        asm.bind(inner);
        asm.cbz(X15, yes);
        asm.ldrb(X16, X13, 0);
        asm.ldrb(X17, X14, 0);
        asm.cmp_rr(X16, X17);
        asm.b_cond(CC_NE, next_pos);
        asm.add_imm(X13, X13, 1);
        asm.add_imm(X14, X14, 1);
        asm.sub_imm(X15, X15, 1);
        asm.b(inner);
        asm.bind(next_pos);
        asm.cbz(X9, no);
        asm.sub_imm(X9, X9, 1);
        asm.add_imm(X11, X11, 1);
        asm.b(outer);
        asm.bind(yes);
        asm.mov_imm64(X0, 1);
        asm.ret();
        asm.bind(no);
        asm.mov_imm64(X0, 0);
        asm.ret();
    }
    if h.concat {
        // rt_str_concat(a: X0, b: X1) -> X0
        asm.bind(rt.str_concat);
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.stp_pre(X19, X20, SP, -16);
        asm.stp_pre(X21, X22, SP, -16);
        asm.mov_rr(X19, X0); // a
        asm.mov_rr(X20, X1); // b
        asm.ldr(X21, X19, 0); // len_a
        asm.ldr(X22, X20, 0); // len_b
        asm.add_rr(X0, X21, X22);
        asm.add_imm(X0, X0, 8);
        asm.bl(rt.alloc);
        // Save new string ptr in X23 (save/restore X23/X24)
        asm.stp_pre(X23, X24, SP, -16);
        asm.mov_rr(X23, X0);
        asm.add_rr(X9, X21, X22);
        asm.str(X9, X23, 0);
        // Copy a
        asm.add_imm(X0, X23, 8);
        asm.add_imm(X1, X19, 8);
        asm.mov_rr(X2, X21);
        asm.bl(rt.copy);
        // Copy b
        asm.add_imm(X0, X23, 8);
        asm.add_rr(X0, X0, X21);
        asm.add_imm(X1, X20, 8);
        asm.mov_rr(X2, X22);
        asm.bl(rt.copy);
        asm.mov_rr(X0, X23);
        asm.ldp_post(X23, X24, SP, 16);
        asm.ldp_post(X21, X22, SP, 16);
        asm.ldp_post(X19, X20, SP, 16);
        asm.ldp_post(FP, LR, SP, 16);
        asm.ret();
    }
    if h.print_float || h.print_int || h.int_to_str || h.float_string {
        let digit_loop = asm.label();
        let write_line = asm.label();
        if h.print_float {
            asm.bind(rt.print_float);
            emit_float_string(asm, rodata, rt.alloc, digit_loop, Some(write_line));
        }
        if h.float_string {
            asm.bind(rt.float_to_str);
            emit_float_string(asm, rodata, rt.alloc, digit_loop, None);
        }
        let magnitude = asm.label();
        if h.int_to_str {
            // rt_int_to_str(val: X0) -> X0
            asm.bind(rt.int_to_str);
            asm.stp_pre(FP, LR, SP, -16);
            asm.mov_rr(FP, SP);
            asm.stp_pre(X19, X20, SP, -16);
            asm.mov_rr(X19, X0); // original signed value
            asm.mov_imm64(X0, 32);
            asm.bl(rt.alloc);
            asm.mov_rr(X20, X0); // string buffer ptr
            // cursor X11 = X20 + 32
            asm.add_imm(X11, X20, 32);

            asm.b(magnitude);
        }
        if h.print_int {
            // A null string destination selects a single write from the stack.
            asm.bind(rt.print_int);
            print_buffer(asm);
        }
        asm.bind(magnitude);
        // magnitude X9 = abs(X19) as u64
        asm.mov_rr(X9, X19);
        asm.cmp_imm(X19, 0);
        let non_neg = asm.label();
        asm.b_cond(CC_GE, non_neg);
        asm.sub_rr(X9, XZR, X19);
        asm.bind(non_neg);
        asm.mov_imm64(X10, 10);
        asm.bind(digit_loop);
        asm.udiv(X12, X9, X10); // q = mag / 10
        asm.msub(X13, X12, X10, X9); // rem = mag - q * 10
        asm.add_imm(X13, X13, 48);
        asm.sub_imm(X11, X11, 1);
        asm.strb(X13, X11, 0);
        asm.mov_rr(X9, X12);
        asm.cbnz(X9, digit_loop);
        // If negative, prepend '-'
        asm.cmp_imm(X19, 0);
        let no_minus = asm.label();
        asm.b_cond(CC_GE, no_minus);
        asm.sub_imm(X11, X11, 1);
        asm.mov_imm64(X13, 45);
        asm.strb(X13, X11, 0);
        asm.bind(no_minus);
        let string = asm.label();
        if h.print_int || h.print_float {
            if h.int_to_str || h.float_string {
                asm.cbnz(X20, string);
            }
            if h.print_float {
                asm.bind(write_line);
            }
            asm.mov_imm64(X0, 1);
            asm.mov_rr(X1, X11);
            asm.add_imm(X2, SP, 32);
            asm.sub_rr(X2, X2, X11);
            asm.syscall(os, 64, 4);
            asm.add_sp(32);
            asm.ldp_post(X19, X20, SP, 16);
            asm.ret();
        }
        if h.int_to_str || h.float_string {
            asm.bind(string);
            // len = (X20 + 32) - X11
            asm.add_imm(X12, X20, 32);
            asm.sub_rr(X12, X12, X11);
            asm.str(X12, X20, 0);
            asm.add_imm(X0, X20, 8);
            asm.mov_rr(X1, X11);
            asm.mov_rr(X2, X12);
            asm.bl(rt.copy);
            asm.mov_rr(X0, X20);
            asm.ldp_post(X19, X20, SP, 16);
            asm.ldp_post(FP, LR, SP, 16);
            asm.ret();
        }
    }
    if h.percent {
        // rt_percent(val: X0, rate: X1, sign: X2) -> X0
        // Exact decomposition: v = 100a + b, r = 100c + d
        // result = v + sign * (a*r + b*c) + floor_div_100(sign * b * d + 50)
        asm.bind(rt.percent);
        asm.mov_imm64(X9, 100);
        asm.sdiv(X10, X0, X9); // a = v / 100
        asm.msub(X11, X10, X9, X0); // b = v % 100
        asm.sdiv(X12, X1, X9); // c = r / 100
        asm.msub(X13, X12, X9, X1); // d = r % 100
        asm.mul_rr(X14, X10, X1); // a * r
        asm.mul_rr(X15, X11, X12); // b * c
        asm.add_rr(X14, X14, X15); // a*r + b*c
        asm.mul_rr(X14, X14, X2); // sign * (a*r + b*c)
        asm.add_rr(X0, X0, X14); // v + sign*(a*r + b*c)
        asm.mul_rr(X14, X11, X13); // b * d
        asm.mul_rr(X14, X14, X2); // sign * b * d
        asm.add_imm(X14, X14, 50); // t = sign*b*d + 50
        asm.sdiv(X15, X14, X9); // t / 100
        asm.msub(X13, X15, X9, X14); // t % 100
        asm.add_rr(X0, X0, X15);
        // If remainder < 0, subtract 1
        asm.cmp_imm(X13, 0);
        let pct_done = asm.label();
        asm.b_cond(CC_GE, pct_done);
        asm.sub_imm(X0, X0, 1);
        asm.bind(pct_done);
        asm.ret();
    }
    if h.list_new {
        // rt_list_new(len: X0) -> X0 ([len, cap, data_ptr, inline_elems...])
        asm.bind(rt.list_new);
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.stp_pre(X19, X20, SP, -16);
        asm.mov_rr(X19, X0); // len
        asm.mov_imm64(X9, 8);
        asm.mul_rr(X0, X19, X9);
        asm.add_imm(X0, X0, 24);
        // Reserve two inline words for the prefix cache after growth.
        asm.mov_imm64(X9, 40);
        asm.cmp_imm(X0, 40);
        asm.csel(X0, X9, X0, CC_CC);
        // List owners need a cell header even when the caller uses an arena.
        asm.bl(list_heap);
        asm.str(X19, X0, 0); // len
        asm.str(X19, X0, 8); // cap
        asm.add_imm(X9, X0, 24);
        asm.str(X9, X0, 16); // data_ptr
        asm.ldp_post(X19, X20, SP, 16);
        asm.ldp_post(FP, LR, SP, 16);
        asm.ret();
    }
    if h.list_append {
        // rt_list_append(list: X0, val: X1)
        asm.bind(rt.list_append);
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.stp_pre(X19, X20, SP, -16);
        asm.stp_pre(X21, X22, SP, -16);
        asm.mov_rr(X19, X0); // list
        asm.mov_rr(X20, X1); // val
        asm.ldr(X21, X19, 0); // len
        asm.ldr(X22, X19, 8); // cap
        // Quadruple small buffers to skip intermediate slabs, then double.
        asm.cmp_imm(X22, MAPPED_LIST_CAPACITY);
        asm.add_rr(X22, X22, X22);
        asm.add_rr(X9, X22, X22);
        asm.csel(X22, X9, X22, CC_CC);
        asm.mov_imm64(X9, 16);
        asm.cmp_imm(X22, 16);
        asm.csel(X22, X9, X22, CC_CC);
        asm.mov_imm64(X9, 8);
        asm.mul_rr(X0, X22, X9);
        asm.stp_pre(X23, X24, SP, -16);
        let heap = asm.label();
        let copy = asm.label();
        let publish = asm.label();
        asm.cmp_imm(X22, MAPPED_LIST_CAPACITY);
        asm.b_cond(CC_CC, heap);
        page_length(asm, X0);
        map_pages(asm, os);
        asm.sub_imm(X9, X19, 8);
        asm.str(XZR, X9, 0);
        asm.b(copy);
        asm.bind(heap);
        asm.bl(list_heap);
        asm.bind(copy);
        asm.mov_rr(X23, X0); // new_data
        asm.ldr(X1, X19, 16); // old_data
        asm.mov_imm64(X9, 8);
        asm.mul_rr(X2, X21, X9);
        asm.bl(rt.copy);
        asm.cmp_imm(X21, MAPPED_LIST_CAPACITY);
        asm.b_cond(CC_CC, publish);
        asm.ldr(X0, X19, 16);
        asm.add_imm(X9, X19, 24);
        asm.cmp_rr(X0, X9);
        asm.b_cond(CC_EQ, publish);
        asm.mov_rr(X1, X21);
        unmap_list(asm, os);
        asm.bind(publish);
        asm.str(XZR, X19, 24);
        asm.str(XZR, X19, 32);
        asm.str(X22, X19, 8);
        asm.str(X23, X19, 16);
        asm.ldp_post(X23, X24, SP, 16);
        asm.ldr(X9, X19, 16);
        asm.mov_imm64(X10, 8);
        asm.mul_rr(X11, X21, X10);
        asm.add_rr(X9, X9, X11);
        asm.str(X20, X9, 0);
        asm.add_imm(X21, X21, 1);
        asm.str(X21, X19, 0);
        asm.ldp_post(X21, X22, SP, 16);
        asm.ldp_post(X19, X20, SP, 16);
        asm.ldp_post(FP, LR, SP, 16);
        asm.ret();
    }
    for (i, label) in rt.list_sum.iter().enumerate() {
        if h.list_sum[i] {
            asm.bind(*label);
            emit_list_sum(asm, i, (i == 0).then_some(rt.prefix));
        }
    }

    if h.list_take {
        // rt_list_take(list: X0, count: X1) -> X0
        asm.bind(rt.list_take);
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.stp_pre(X19, X20, SP, -16);
        asm.mov_rr(X19, X0); // src list
        // clamp X1 to [0, src.len]
        asm.cmp_imm(X1, 0);
        let non_neg_cnt = asm.label();
        asm.b_cond(CC_GE, non_neg_cnt);
        asm.mov_imm64(X1, 0);
        asm.bind(non_neg_cnt);
        asm.ldr(X9, X19, 0);
        asm.cmp_rr(X1, X9);
        let cap_ok = asm.label();
        asm.b_cond(CC_LE, cap_ok);
        asm.mov_rr(X1, X9);
        asm.bind(cap_ok);
        asm.mov_rr(X20, X1); // clamped count
        asm.mov_rr(X0, X20);
        asm.bl(rt.list_new);
        asm.stp_pre(X21, X22, SP, -16);
        asm.mov_rr(X21, X0); // dst list
        asm.ldr(X0, X21, 16); // dst data
        asm.ldr(X1, X19, 16); // src data
        asm.mov_imm64(X9, 8);
        asm.mul_rr(X2, X20, X9);
        asm.bl(rt.copy);
        asm.mov_rr(X0, X21);
        asm.ldp_post(X21, X22, SP, 16);
        asm.ldp_post(X19, X20, SP, 16);
        asm.ldp_post(FP, LR, SP, 16);
        asm.ret();
    }
    if h.file_read {
        // rt_file_read(path: X0) -> X0
        asm.bind(rt.file_read);
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.stp_pre(X19, X20, SP, -16);
        asm.stp_pre(X21, X22, SP, -16);
        asm.mov_rr(X19, X0); // path str
        // Allocate NUL-terminated path copy
        asm.ldr(X20, X19, 0);
        asm.add_imm(X0, X20, 1);
        asm.bl(rt.alloc);
        asm.mov_rr(X21, X0); // c_path
        asm.add_imm(X1, X19, 8);
        asm.mov_rr(X2, X20);
        asm.bl(rt.copy);
        asm.add_rr(X9, X21, X20);
        asm.strb(XZR, X9, 0);
        // Open file O_RDONLY
        let open_failed = asm.label();
        match os {
            Aarch64Os::Linux => {
                asm.mov_imm64(X0, (-100i64) as u64); // AT_FDCWD
                asm.mov_rr(X1, X21);
                asm.mov_imm64(X2, 0); // O_RDONLY
                asm.mov_imm64(X3, 0);
                asm.syscall(os, 56, 5); // openat
                asm.mov_rr(X21, X0); // fd
                asm.cmp_imm(X21, 0);
                asm.b_cond(CC_LT, open_failed);
            }
            Aarch64Os::MacOs => {
                asm.mov_rr(X0, X21);
                asm.mov_imm64(X1, 0); // O_RDONLY
                asm.mov_imm64(X2, 0);
                asm.syscall(os, 56, 5); // open (sets Carry flag on error)
                asm.b_cond(CC_CS, open_failed);
                asm.mov_rr(X21, X0); // fd
            }
        }
        let have_fd = asm.label();
        asm.b(have_fd);
        asm.bind(open_failed);
        asm.mov_imm64(X21, u64::MAX);
        asm.bind(have_fd);
        // Allocate 65544-byte string buffer [len: i64, data[65536]]
        asm.mov_imm64(X0, 65544);
        asm.bl(rt.alloc);
        asm.mov_rr(X22, X0);
        asm.str(XZR, X22, 0);
        asm.cmp_imm(X21, 0);
        let read_done = asm.label();
        asm.b_cond(CC_LT, read_done);
        // Read loop up to 65536 bytes
        asm.mov_imm64(X20, 0); // total bytes read
        let read_loop = asm.label();
        let read_close = asm.label();
        asm.bind(read_loop);
        asm.mov_imm64(X9, 65536);
        asm.sub_rr(X2, X9, X20);
        asm.cbz(X2, read_close);
        asm.mov_rr(X0, X21);
        asm.add_imm(X1, X22, 8);
        asm.add_rr(X1, X1, X20);
        asm.syscall(os, 63, 3); // read(fd, buf + total, rem)
        asm.cmp_imm(X0, 0);
        asm.b_cond(CC_LE, read_close);
        asm.add_rr(X20, X20, X0);
        asm.b(read_loop);
        asm.bind(read_close);
        asm.str(X20, X22, 0);
        asm.mov_rr(X0, X21);
        asm.syscall(os, 57, 6); // close(fd)
        asm.bind(read_done);
        asm.mov_rr(X0, X22);
        asm.ldp_post(X21, X22, SP, 16);
        asm.ldp_post(X19, X20, SP, 16);
        asm.ldp_post(FP, LR, SP, 16);
        asm.ret();
    }
    if h.file_write {
        // rt_file_write(path: X0, content: X1)
        asm.bind(rt.file_write);
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.stp_pre(X19, X20, SP, -16);
        asm.stp_pre(X21, X22, SP, -16);
        asm.mov_rr(X19, X0); // path
        asm.mov_rr(X20, X1); // content
        asm.ldr(X21, X19, 0);
        asm.add_imm(X0, X21, 1);
        asm.bl(rt.alloc);
        asm.mov_rr(X22, X0); // c_path
        asm.add_imm(X1, X19, 8);
        asm.mov_rr(X2, X21);
        asm.bl(rt.copy);
        asm.add_rr(X9, X22, X21);
        asm.strb(XZR, X9, 0);
        let write_done = asm.label();
        match os {
            Aarch64Os::Linux => {
                asm.mov_imm64(X0, (-100i64) as u64);
                asm.mov_rr(X1, X22);
                asm.mov_imm64(X2, 0x241); // O_WRONLY|O_CREAT|O_TRUNC
                asm.mov_imm64(X3, 0o644);
                asm.syscall(os, 56, 5);
                asm.mov_rr(X21, X0); // fd
                asm.cmp_imm(X21, 0);
                asm.b_cond(CC_LT, write_done);
            }
            Aarch64Os::MacOs => {
                asm.mov_rr(X0, X22);
                asm.mov_imm64(X1, 0x601); // Darwin O_WRONLY|O_CREAT|O_TRUNC
                asm.mov_imm64(X2, 0o644);
                asm.syscall(os, 56, 5);
                asm.b_cond(CC_CS, write_done);
                asm.mov_rr(X21, X0); // fd
            }
        }
        asm.mov_rr(X0, X21);
        asm.add_imm(X1, X20, 8);
        asm.ldr(X2, X20, 0);
        asm.syscall(os, 64, 4); // write
        asm.mov_rr(X0, X21);
        asm.syscall(os, 57, 6); // close
        asm.bind(write_done);
        asm.ldp_post(X21, X22, SP, 16);
        asm.ldp_post(X19, X20, SP, 16);
        asm.ldp_post(FP, LR, SP, 16);
        asm.ret();
    }
    if h.clock {
        // rt_clock_ms() -> X0
        asm.bind(rt.clock_ms);
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.sub_sp(16);
        match os {
            Aarch64Os::Linux => {
                asm.mov_imm64(X0, 1); // CLOCK_MONOTONIC
                asm.mov_rr(X1, SP);
                asm.syscall(os, 113, 116);
                asm.ldr(X9, SP, 0); // tv_sec
                asm.ldr(X10, SP, 8); // tv_nsec
                asm.mov_imm64(X11, 1000);
                asm.mul_rr(X9, X9, X11);
                asm.mov_imm64(X12, 1_000_000);
                asm.udiv(X10, X10, X12);
                asm.add_rr(X0, X9, X10);
            }
            Aarch64Os::MacOs => {
                // Zero timeval buffer because Darwin tv_usec is 32-bit at [SP + 8].
                asm.str(XZR, SP, 0);
                asm.str(XZR, SP, 8);
                asm.mov_rr(X0, SP);
                asm.mov_imm64(X1, 0);
                asm.syscall(os, 113, 116); // gettimeofday
                asm.ldr(X9, SP, 0); // tv_sec
                asm.ldr(X10, SP, 8); // tv_usec (zero-extended in lower 32 bits)
                asm.mov_imm64(X11, 1000);
                asm.mul_rr(X9, X9, X11);
                asm.udiv(X10, X10, X11);
                asm.add_rr(X0, X9, X10);
            }
        }
        asm.add_sp(16);
        asm.ldp_post(FP, LR, SP, 16);
        asm.ret();
    }
    if h.serve_http {
        // rt_serve_http_once(port: X0, body: X1) -> X0 (bytes written or -1)
        asm.bind(rt.serve_http);
        let http_end_off = push_string(rodata, "\r\nConnection: close\r\n\r\n");
        let http_hdr_off = push_string(rodata, "HTTP/1.1 200 OK\r\nContent-Length: ");
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.stp_pre(X19, X20, SP, -16);
        asm.stp_pre(X21, X22, SP, -16);
        asm.stp_pre(X23, X24, SP, -16);
        asm.mov_rr(X19, X0); // port
        asm.mov_rr(X20, X1); // body str
        asm.sub_sp(1056); // [0..16] sockaddr_in, [16..20] optval=1, [32..1056] req buf
        // socket(AF_INET=2, SOCK_STREAM=1, 0)
        asm.mov_imm64(X0, 2);
        asm.mov_imm64(X1, 1);
        asm.mov_imm64(X2, 0);
        asm.syscall(os, 198, 97);
        asm.mov_rr(X21, X0); // listen_fd
        let http_fail = asm.label();
        asm.cmp_imm(X21, 0);
        asm.b_cond(CC_LT, http_fail);
        // setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &1, 4)
        asm.mov_imm64(X9, 1);
        asm.strw(X9, SP, 16);
        asm.mov_rr(X0, X21);
        let (sol_socket, so_reuseaddr) = match os {
            Aarch64Os::Linux => (1, 2),
            Aarch64Os::MacOs => (0xFFFF, 0x0004),
        };
        asm.mov_imm64(X1, sol_socket);
        asm.mov_imm64(X2, so_reuseaddr);
        asm.add_imm(X3, SP, 16);
        asm.mov_imm64(X4, 4);
        asm.syscall(os, 208, 105);
        // Build sockaddr_in for 127.0.0.1:htons(port)
        asm.str(XZR, SP, 0);
        asm.str(XZR, SP, 8);
        match os {
            Aarch64Os::Linux => {
                asm.mov_imm64(X9, 2); // AF_INET
                asm.strh(X9, SP, 0);
            }
            Aarch64Os::MacOs => {
                asm.mov_imm64(X9, 16); // sin_len = 16
                asm.strb(X9, SP, 0);
                asm.mov_imm64(X9, 2); // sin_family = AF_INET
                asm.strb(X9, SP, 1);
            }
        }
        // htons(port)
        asm.mov_imm64(X10, 0xFF);
        asm.and_rr(X11, X19, X10);
        asm.mov_imm64(X12, 8);
        asm.lslv(X11, X11, X12);
        asm.lsrv(X13, X19, X12);
        asm.and_rr(X13, X13, X10);
        asm.orr_rr(X11, X11, X13);
        asm.strh(X11, SP, 2);
        // 127.0.0.1 in network byte order = 0x0100007F
        asm.mov_imm64(X9, 0x0100_007F);
        asm.strw(X9, SP, 4);
        // bind(listen_fd, sp, 16)
        asm.mov_rr(X0, X21);
        asm.mov_rr(X1, SP);
        asm.mov_imm64(X2, 16);
        asm.syscall(os, 200, 104);
        let http_close_fail = asm.label();
        asm.cmp_imm(X0, 0);
        asm.b_cond(CC_LT, http_close_fail);
        // listen(listen_fd, 8)
        asm.mov_rr(X0, X21);
        asm.mov_imm64(X1, 8);
        asm.syscall(os, 201, 106);
        asm.cmp_imm(X0, 0);
        asm.b_cond(CC_LT, http_close_fail);
        // accept(listen_fd, 0, 0)
        asm.mov_rr(X0, X21);
        asm.mov_imm64(X1, 0);
        asm.mov_imm64(X2, 0);
        asm.syscall(os, 202, 30);
        asm.mov_rr(X22, X0); // client_fd
        asm.cmp_imm(X22, 0);
        asm.b_cond(CC_LT, http_close_fail);
        // Drain request header
        asm.mov_rr(X0, X22);
        asm.add_imm(X1, SP, 32);
        asm.mov_imm64(X2, 1024);
        asm.syscall(os, 63, 3);
        // Build response: "HTTP/1.1 200 OK\r\nContent-Length: " + int_to_str(len(body)) + "\r\nConnection: close\r\n\r\n" + body
        asm.ldr(X0, X20, 0);
        asm.bl(rt.int_to_str);
        asm.mov_rr(X23, X0); // len_str
        asm.mov_rodata_addr(X0, http_hdr_off);
        asm.mov_rr(X1, X23);
        asm.bl(rt.str_concat);
        asm.mov_rodata_addr(X1, http_end_off);
        asm.bl(rt.str_concat);
        asm.mov_rr(X1, X20);
        asm.bl(rt.str_concat);
        asm.mov_rr(X23, X0); // full response string
        asm.ldr(X24, X23, 0); // response length
        asm.mov_rr(X0, X22);
        asm.add_imm(X1, X23, 8);
        asm.mov_rr(X2, X24);
        asm.syscall(os, 64, 4); // write response
        asm.mov_rr(X24, X0); // bytes written
        asm.mov_rr(X0, X22);
        asm.syscall(os, 57, 6); // close client_fd
        asm.mov_rr(X0, X21);
        asm.syscall(os, 57, 6); // close listen_fd
        asm.mov_rr(X0, X24);
        let http_ret = asm.label();
        asm.b(http_ret);
        asm.bind(http_close_fail);
        asm.mov_rr(X0, X21);
        asm.syscall(os, 57, 6);
        asm.bind(http_fail);
        asm.mov_imm64(X0, u64::MAX);
        asm.bind(http_ret);
        asm.add_sp(1056);
        asm.ldp_post(X23, X24, SP, 16);
        asm.ldp_post(X21, X22, SP, 16);
        asm.ldp_post(X19, X20, SP, 16);
        asm.ldp_post(FP, LR, SP, 16);
        asm.ret();
    }
    if h.c_ffi_str {
        emit_c_strings(asm, &rt);
    }
    if h.host_std {
        emit_host_std(asm, os, rodata, &rt);
    }

    rt
}

fn emit_c_strings(a: &mut Aarch64Asm, rt: &RuntimeLabels) {
    // str_to_cstr(text: X0) -> X0 (NUL-terminated copy)
    a.bind(rt.str_to_cstr);
    a.stp_pre(FP, LR, SP, -16);
    a.stp_pre(X19, X20, SP, -16);
    a.mov_rr(X19, X0);
    a.ldr(X0, X19, 0);
    a.add_imm(X0, X0, 1);
    a.bl(rt.alloc);
    a.mov_rr(X20, X0);
    a.add_imm(X1, X19, 8);
    a.ldr(X2, X19, 0);
    a.bl(rt.copy);
    a.strb(XZR, X0, 0); // rt_copy leaves X0 at the end
    a.mov_rr(X0, X20);
    a.ldp_post(X19, X20, SP, 16);
    a.ldp_post(FP, LR, SP, 16);
    a.ret();

    // cstr_to_str(ptr: X0) -> X0 (NULL becomes "")
    a.bind(rt.cstr_to_str);
    a.stp_pre(FP, LR, SP, -16);
    a.stp_pre(X19, X20, SP, -16);
    a.mov_rr(X19, X0);
    a.mov_imm64(X20, 0);
    let scan = a.label();
    let measured = a.label();
    a.cbz(X19, measured);
    a.bind(scan);
    a.add_rr(X9, X19, X20);
    a.ldrb(X9, X9, 0);
    a.cbz(X9, measured);
    a.add_imm(X20, X20, 1);
    a.b(scan);
    a.bind(measured);
    a.add_imm(X0, X20, 8);
    a.bl(rt.alloc);
    a.str(X20, X0, 0);
    a.mov_rr(X1, X19);
    a.mov_rr(X2, X20);
    a.mov_rr(X19, X0);
    a.add_imm(X0, X0, 8);
    a.bl(rt.copy);
    a.mov_rr(X0, X19);
    a.ldp_post(X19, X20, SP, 16);
    a.ldp_post(FP, LR, SP, 16);
    a.ret();
}

fn push_cstr(rodata: &mut Vec<u8>, s: &str) -> usize {
    let off = rodata.len();
    rodata.extend_from_slice(s.as_bytes());
    rodata.push(0);
    rodata.resize(rodata.len().next_multiple_of(8), 0);
    off
}

// [header_len: u32][module][func][ret_kind: u8][arg_count: u8][arg_kinds: u8...]
// The header after its length is the request prefix `native_rt` reads.
fn push_host_desc(
    rodata: &mut Vec<u8>,
    module: &str,
    func: &str,
    ret_kind: HostValKind,
    arg_kinds: &[HostValKind],
) -> usize {
    let off = rodata.len();
    let header_len = 4 + module.len() + 4 + func.len() + 2;
    push_u32(rodata, header_len as u32);
    for name in [module, func] {
        push_u32(rodata, name.len() as u32);
        rodata.extend_from_slice(name.as_bytes());
    }
    rodata.push(ret_kind as u8);
    rodata.push(arg_kinds.len() as u8);
    rodata.extend(arg_kinds.iter().map(|&k| k as u8));
    rodata.resize(rodata.len().next_multiple_of(8), 0);
    off
}

// The compiling executable's path only means something on the OS it runs on.
fn default_native_rt_bin(os: Aarch64Os) -> String {
    const INSTALLED: &str = "/usr/local/bin/clarity";
    let same_os = match os {
        Aarch64Os::Linux => cfg!(target_os = "linux"),
        Aarch64Os::MacOs => cfg!(target_os = "macos"),
    };
    let Some(exe) = std::env::current_exe().ok().filter(|_| same_os) else {
        return INSTALLED.into();
    };
    if exe.file_name().is_some_and(|n| n == "clarity") {
        return exe.to_string_lossy().into_owned();
    }
    // Test binaries live in target/<profile>/deps, next to target/<profile>/clarity.
    exe.ancestors()
        .skip(1)
        .take(2)
        .map(|dir| dir.join("clarity"))
        .find(|candidate| candidate.is_file())
        .map_or(INSTALLED.into(), |p| p.to_string_lossy().into_owned())
}

// Kind of the values held by a list, optional or successful result, by HostValKind.
const INNER_KIND: [HostValKind; 18] = {
    use HostValKind::*;
    [
        Void, Void, Void, Void, Void, Str, Int, Void, Handle, ListStr, Str, Int, Int, Float, Bool,
        Str, ListStr, OptStr,
    ]
};

const HOST_IO_FAILED: u16 = 5;

// Client side of the `clarity __native-rt` wire protocol in `crate::native_rt`.
fn emit_host_std(a: &mut Aarch64Asm, os: Aarch64Os, rodata: &mut Vec<u8>, rt: &RuntimeLabels) {
    let ensure = a.label();
    let write_raw = a.label();
    let read_raw = a.label();
    let write_scalar = a.label();
    let read_scalar = a.label();
    let write_str = a.label();
    let read_str = a.label();
    let encode = a.label();
    let decode = a.label();
    let trap = a.label();
    let inner_kind = rodata.len();
    rodata.extend(INNER_KIND.map(|k| k as u8));
    rodata.resize(rodata.len().next_multiple_of(8), 0);

    a.bind(ensure);
    emit_host_spawn(a, os, rodata);

    // Transfer exactly X2 bytes at X1. A closed pipe or an error other than EINTR traps.
    for (label, fd, linux_nr, macos_nr) in
        [(write_raw, HOST_WFD, 64, 4), (read_raw, HOST_RFD, 63, 3)]
    {
        a.bind(label);
        a.stp_pre(X19, X20, SP, -16);
        a.mov_rr(X19, X1);
        a.mov_rr(X20, X2);
        let next = a.label();
        let done = a.label();
        let moved = a.label();
        let failed = a.label();
        a.bind(next);
        a.cbz(X20, done);
        a.ldr(X0, X28, fd);
        a.mov_rr(X1, X19);
        a.mov_rr(X2, X20);
        a.syscall(os, linux_nr, macos_nr);
        match os {
            Aarch64Os::Linux => {
                a.cmp_imm(X0, 0);
                a.b_cond(CC_GT, moved);
                a.emit(0xB100_101F); // CMN X0,#4 (-EINTR)
            }
            Aarch64Os::MacOs => {
                let error = a.label();
                a.b_cond(CC_CS, error);
                a.cbnz(X0, moved);
                a.b(failed);
                a.bind(error);
                a.cmp_imm(X0, 4); // EINTR
            }
        }
        a.b_cond(CC_EQ, next);
        a.bind(failed);
        a.brk(HOST_IO_FAILED);
        a.bind(moved);
        a.add_rr(X19, X19, X0);
        a.sub_rr(X20, X20, X0);
        a.b(next);
        a.bind(done);
        a.ldp_post(X19, X20, SP, 16);
        a.ret();
    }

    // write_scalar(value: X0, bytes: X2)
    a.bind(write_scalar);
    a.stp_pre(FP, LR, SP, -16);
    a.stp_pre(X0, XZR, SP, -16);
    a.mov_rr(X1, SP);
    a.bl(write_raw);
    a.add_sp(16);
    a.ldp_post(FP, LR, SP, 16);
    a.ret();

    // read_scalar(bytes: X2) -> X0 (zero-extended)
    a.bind(read_scalar);
    a.stp_pre(FP, LR, SP, -16);
    a.stp_pre(XZR, XZR, SP, -16);
    a.mov_rr(X1, SP);
    a.bl(read_raw);
    a.ldp_post(X0, X9, SP, 16);
    a.ldp_post(FP, LR, SP, 16);
    a.ret();

    // write_str(text: X0)
    a.bind(write_str);
    a.stp_pre(FP, LR, SP, -16);
    a.stp_pre(X19, X20, SP, -16);
    a.mov_rr(X19, X0);
    a.ldr(X0, X19, 0);
    a.mov_imm64(X2, 4);
    a.bl(write_scalar);
    a.add_imm(X1, X19, 8);
    a.ldr(X2, X19, 0);
    a.bl(write_raw);
    a.ldp_post(X19, X20, SP, 16);
    a.ldp_post(FP, LR, SP, 16);
    a.ret();

    // read_str() -> X0
    a.bind(read_str);
    a.stp_pre(FP, LR, SP, -16);
    a.stp_pre(X19, X20, SP, -16);
    a.mov_imm64(X2, 4);
    a.bl(read_scalar);
    a.mov_rr(X20, X0);
    a.add_imm(X0, X20, 8);
    a.bl(rt.alloc);
    a.mov_rr(X19, X0);
    a.str(X20, X19, 0);
    a.add_imm(X1, X19, 8);
    a.mov_rr(X2, X20);
    a.bl(read_raw);
    a.mov_rr(X0, X19);
    a.ldp_post(X19, X20, SP, 16);
    a.ldp_post(FP, LR, SP, 16);
    a.ret();

    let enter = |a: &mut Aarch64Asm| {
        a.stp_pre(FP, LR, SP, -16);
        a.stp_pre(X19, X20, SP, -16);
        a.stp_pre(X21, X22, SP, -16);
    };
    let leave = |a: &mut Aarch64Asm| {
        a.ldp_post(X21, X22, SP, 16);
        a.ldp_post(X19, X20, SP, 16);
        a.ldp_post(FP, LR, SP, 16);
        a.ret();
    };
    // Jump to the shape of the kind in X20. Falls through for optionals and results.
    let dispatch = |a: &mut Aarch64Asm, void, word, text, boxed, flat| {
        use HostValKind::*;
        a.cbz(X20, void);
        for (kind, cc, shape) in [
            (Str, CC_CC, word),
            (Str, CC_EQ, text),
            (Handle, CC_EQ, word),
            (ListStr, CC_EQ, boxed),
            (ListListStr, CC_EQ, boxed),
            (ListListStr, CC_CC, flat), // ListInt, ListHandle
        ] {
            a.cmp_imm(X20, kind as u32);
            a.b_cond(cc, shape);
        }
    };
    let load_inner_kind = |a: &mut Aarch64Asm, rd: u32| {
        a.mov_rodata_addr(X9, inner_kind);
        a.add_rr(X9, X9, X20);
        a.ldrb(rd, X9, 0);
    };

    // encode(value: X0, kind: X1). X19 = value or element cursor, X20 = kind.
    {
        a.bind(encode);
        enter(a);
        a.mov_rr(X19, X0);
        a.mov_rr(X20, X1);
        let [done, word, text, boxed, flat] = std::array::from_fn(|_| a.label());
        dispatch(a, done, word, text, boxed, flat);

        // [tag, payload]: tag 0 is Some/Ok, 1 is None/Err. Err carries text.
        let nested = a.label();
        a.ldr(X0, X19, 0);
        a.mov_imm64(X2, 1);
        a.bl(write_scalar);
        a.ldr(X9, X19, 0);
        a.ldr(X0, X19, 8);
        let failure = a.label();
        a.cbnz(X9, failure);
        load_inner_kind(a, X1);
        a.b(nested);
        a.bind(failure);
        a.cmp_imm(X20, HostValKind::ResultInt as u32);
        a.b_cond(CC_CC, done);
        a.mov_imm64(X1, HostValKind::Str as u64);
        a.bind(nested);
        a.bl(encode);
        a.b(done);

        a.bind(word);
        a.mov_rr(X0, X19);
        a.mov_imm64(X2, 8);
        a.bl(write_scalar);
        a.b(done);

        a.bind(text);
        a.mov_rr(X0, X19);
        a.bl(write_str);
        a.b(done);

        a.bind(flat);
        a.ldr(X0, X19, 0);
        a.mov_imm64(X2, 4);
        a.bl(write_scalar);
        a.ldr(X1, X19, 16);
        a.ldr(X2, X19, 0);
        a.mov_imm64(X9, 8);
        a.mul_rr(X2, X2, X9);
        a.bl(write_raw);
        a.b(done);

        a.bind(boxed);
        a.ldr(X21, X19, 0);
        a.mov_rr(X0, X21);
        a.mov_imm64(X2, 4);
        a.bl(write_scalar);
        a.ldr(X19, X19, 16);
        load_inner_kind(a, X22);
        let element = a.label();
        a.bind(element);
        a.cbz(X21, done);
        a.ldr(X0, X19, 0);
        a.mov_rr(X1, X22);
        a.bl(encode);
        a.add_imm(X19, X19, 8);
        a.sub_imm(X21, X21, 1);
        a.b(element);

        a.bind(done);
        leave(a);
    }

    // decode(kind: X0) -> X0. X19 roots the container while its children allocate.
    {
        a.bind(decode);
        enter(a);
        a.mov_rr(X20, X0);
        a.mov_imm64(X0, 0);
        let [done, word, text, boxed, flat] = std::array::from_fn(|_| a.label());
        let container = a.label();
        dispatch(a, done, word, text, boxed, flat);

        a.mov_imm64(X0, 16);
        a.bl(rt.alloc);
        a.mov_rr(X19, X0);
        a.str(XZR, X19, 0);
        a.str(XZR, X19, 8);
        a.mov_imm64(X2, 1);
        a.bl(read_scalar);
        a.str(X0, X19, 0);
        let failure = a.label();
        let nested = a.label();
        a.cbnz(X0, failure);
        load_inner_kind(a, X0);
        a.b(nested);
        a.bind(failure);
        a.cmp_imm(X20, HostValKind::ResultInt as u32);
        a.b_cond(CC_CC, container);
        a.mov_imm64(X0, HostValKind::Str as u64);
        a.bind(nested);
        a.bl(decode);
        a.str(X0, X19, 8);
        a.b(container);

        a.bind(word);
        a.mov_imm64(X2, 8);
        a.bl(read_scalar);
        a.b(done);

        a.bind(text);
        a.bl(read_str);
        a.b(done);

        a.bind(flat);
        a.mov_imm64(X2, 4);
        a.bl(read_scalar);
        a.bl(rt.list_new);
        a.mov_rr(X19, X0);
        a.ldr(X1, X19, 16);
        a.ldr(X2, X19, 0);
        a.mov_imm64(X9, 8);
        a.mul_rr(X2, X2, X9);
        a.bl(read_raw);
        a.b(container);

        a.bind(boxed);
        a.mov_imm64(X2, 4);
        a.bl(read_scalar);
        a.mov_rr(X21, X0);
        a.bl(rt.list_new);
        a.mov_rr(X19, X0);
        a.ldr(X22, X19, 16);
        let element = a.label();
        a.bind(element);
        a.cbz(X21, container);
        load_inner_kind(a, X0);
        a.bl(decode);
        a.str(X0, X22, 0);
        a.add_imm(X22, X22, 8);
        a.sub_imm(X21, X21, 1);
        a.b(element);

        a.bind(container);
        a.mov_rr(X0, X19);
        a.bind(done);
        leave(a);
    }

    // host_call(desc: X0, args: X1) -> X0. The caller's staged args stay rooted.
    a.bind(rt.host_call);
    enter(a);
    a.mov_rr(X19, X0);
    a.mov_rr(X20, X1);
    a.bl(ensure);
    a.ldrw(X2, X19, 0);
    a.add_imm(X1, X19, 4);
    a.bl(write_raw);
    a.ldrw(X9, X19, 0);
    a.add_rr(X19, X19, X9); // [X19 + 2] = ret_kind, [X19 + 3] = arg_count, then kinds
    a.add_imm(X21, X19, 4);
    a.ldrb(X22, X19, 3);
    let arg = a.label();
    let sent = a.label();
    a.bind(arg);
    a.cbz(X22, sent);
    a.ldrb(X0, X21, 0);
    a.mov_imm64(X2, 1);
    a.bl(write_scalar);
    a.ldr(X0, X20, 0);
    a.ldrb(X1, X21, 0);
    a.bl(encode);
    a.add_imm(X20, X20, 8);
    a.add_imm(X21, X21, 1);
    a.sub_imm(X22, X22, 1);
    a.b(arg);
    a.bind(sent);
    a.mov_imm64(X2, 1);
    a.bl(read_scalar);
    a.cbnz(X0, trap);
    a.ldrb(X0, X19, 2);
    a.bl(decode);
    leave(a);

    // The coprocessor reported a trap: print its message and exit(1).
    a.bind(trap);
    a.bl(read_str);
    a.add_imm(X1, X0, 8);
    a.ldr(X2, X0, 0);
    a.mov_imm64(X0, 2);
    a.syscall(os, 64, 4);
    a.mov_rodata_addr(X1, push_cstr(rodata, "\n"));
    a.mov_imm64(X2, 1);
    a.mov_imm64(X0, 2);
    a.syscall(os, 64, 4);
    a.mov_imm64(X0, 1);
    a.syscall(os, 94, 1);
}

// Start `<bin> __native-rt` on two pipes unless it already runs.
fn emit_host_spawn(a: &mut Aarch64Asm, os: Aarch64Os, rodata: &mut Vec<u8>) {
    const ENV_PREFIX: &str = "CLARITY_RT_BIN=";
    const EXEC_FAILED: &str = "clarity: failed to launch native stdlib runtime\n";
    // Frame: four 32-bit pipe fds, then argv.
    const REQUEST_R: u32 = 0;
    const REQUEST_W: u32 = 4;
    const RESPONSE_R: u32 = 8;
    const RESPONSE_W: u32 = 12;
    const ARGV: u32 = 16;
    const FRAME: u32 = 48;

    let running = a.label();
    let failed = a.label();
    let parent = a.label();
    let check = |a: &mut Aarch64Asm| match os {
        Aarch64Os::Linux => {
            a.cmp_imm(X0, 0);
            a.b_cond(CC_LT, failed);
        }
        Aarch64Os::MacOs => a.b_cond(CC_CS, failed),
    };
    a.ldr(X9, X28, HOST_WFD);
    a.cbnz(X9, running);
    a.sub_sp(FRAME);
    for fds in [REQUEST_R, RESPONSE_R] {
        a.add_imm(X0, SP, fds);
        a.mov_imm64(X1, 0);
        a.syscall(os, 59, 42); // pipe2(fds, 0) or pipe() -> (X0, X1)
        check(a);
        if os == Aarch64Os::MacOs {
            a.strw(X0, SP, fds);
            a.strw(X1, SP, fds + 4);
        }
    }
    match os {
        Aarch64Os::Linux => {
            a.mov_imm64(X0, 17); // SIGCHLD
            for r in X1..=X4 {
                a.mov_imm64(r, 0);
            }
            a.syscall(os, 220, 2);
            check(a);
            a.cbnz(X0, parent);
        }
        Aarch64Os::MacOs => {
            a.syscall(os, 220, 2);
            check(a);
            a.cbz(X1, parent); // X1 is 1 in the child
        }
    }

    // Child: only raw syscalls until execve.
    for (fd, target) in [(REQUEST_R, 0), (RESPONSE_W, 1)] {
        let placed = a.label();
        a.ldrw(X0, SP, fd);
        a.cmp_imm(X0, target); // dup3 rejects equal descriptors
        a.b_cond(CC_EQ, placed);
        a.mov_imm64(X1, target.into());
        a.mov_imm64(X2, 0);
        a.syscall(os, 24, 90);
        a.bind(placed);
    }
    for fd in [REQUEST_R, REQUEST_W, RESPONSE_R, RESPONSE_W] {
        let keep = a.label();
        a.ldrw(X0, SP, fd);
        a.cmp_imm(X0, 3);
        a.b_cond(CC_CC, keep);
        a.syscall(os, 57, 6);
        a.bind(keep);
    }
    let entry = a.label();
    let compare = a.label();
    let exec = a.label();
    a.mov_rodata_addr(X10, push_cstr(rodata, &default_native_rt_bin(os)));
    a.mov_rodata_addr(X16, push_cstr(rodata, ENV_PREFIX));
    a.ldr(X11, X28, ENVP);
    a.bind(entry);
    a.ldr(X12, X11, 0);
    a.cbz(X12, exec);
    a.add_imm(X11, X11, 8);
    a.mov_rr(X13, X16);
    a.mov_imm64(X14, ENV_PREFIX.len() as u64);
    a.bind(compare);
    a.ldrb(X15, X12, 0);
    a.ldrb(X9, X13, 0);
    a.cmp_rr(X15, X9);
    a.b_cond(CC_NE, entry);
    a.add_imm(X12, X12, 1);
    a.add_imm(X13, X13, 1);
    a.sub_imm(X14, X14, 1);
    a.cbnz(X14, compare);
    a.ldrb(X15, X12, 0);
    a.cbz(X15, entry); // an empty value keeps the default
    a.mov_rr(X10, X12);
    a.bind(exec);
    a.str(X10, SP, ARGV);
    a.mov_rodata_addr(X9, push_cstr(rodata, "__native-rt"));
    a.str(X9, SP, ARGV + 8);
    a.str(XZR, SP, ARGV + 16);
    a.mov_rr(X0, X10);
    a.add_imm(X1, SP, ARGV);
    a.ldr(X2, X28, ENVP);
    a.syscall(os, 221, 59);
    a.mov_imm64(X0, 2);
    a.mov_rodata_addr(X1, push_cstr(rodata, EXEC_FAILED));
    a.mov_imm64(X2, EXEC_FAILED.len() as u64);
    a.syscall(os, 64, 4);
    a.mov_imm64(X0, 127);
    a.syscall(os, 94, 1);
    a.bind(failed);
    a.brk(HOST_IO_FAILED);

    a.bind(parent);
    for fd in [REQUEST_R, RESPONSE_W] {
        a.ldrw(X0, SP, fd);
        a.syscall(os, 57, 6);
    }
    for (fd, home) in [(REQUEST_W, HOST_WFD), (RESPONSE_R, HOST_RFD)] {
        a.ldrw(X9, SP, fd);
        a.str(X9, X28, home);
    }
    a.add_sp(FRAME);
    a.bind(running);
    a.ret();
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Home {
    Reg(u32),
    FReg(u32),
    Stack(u32),
    Constant(i64),
}

impl Home {
    fn reg(self, fallback: u32) -> u32 {
        if let Self::Reg(r) = self { r } else { fallback }
    }
    fn freg(self, fallback: u32) -> u32 {
        if let Self::FReg(d) = self {
            d
        } else {
            fallback
        }
    }
    fn offset(self, bytes: u32) -> Self {
        if let Self::Stack(n) = self {
            Self::Stack(n + bytes)
        } else {
            self
        }
    }
}

impl Aarch64Asm {
    fn load_and_store(&mut self, src: Home, dst: Home) {
        if src == dst {
            return;
        }
        match (src, dst) {
            (Home::FReg(s), Home::FReg(d)) => self.fmov_d_d(d, s),
            (Home::FReg(s), Home::Stack(off)) => self.store_sp_fslot(s, off),
            (Home::Stack(off), Home::FReg(d)) => self.load_sp_fslot(d, off),
            (Home::Reg(r), Home::FReg(d)) => self.fmov_d_x(d, r),
            (Home::FReg(s), Home::Reg(r)) => self.fmov_x_d(r, s),
            (Home::Constant(c), Home::FReg(d)) => {
                self.mov_imm64(X8, c as u64);
                self.fmov_d_x(d, X8);
            }
            _ => {
                let r = self.input(src, dst.reg(X8));
                self.store(r, dst);
            }
        }
    }
    fn finput(&mut self, home: Home, tmp_d: u32) -> u32 {
        match home {
            Home::FReg(d) => d,
            Home::Stack(off) => {
                self.load_sp_fslot(tmp_d, off);
                tmp_d
            }
            Home::Reg(r) => {
                self.fmov_d_x(tmp_d, r);
                tmp_d
            }
            Home::Constant(c) => {
                self.mov_imm64(X8, c as u64);
                self.fmov_d_x(tmp_d, X8);
                tmp_d
            }
        }
    }
    fn fstore(&mut self, d: u32, home: Home) {
        match home {
            Home::FReg(dst) => self.fmov_d_d(dst, d),
            Home::Stack(off) => self.store_sp_fslot(d, off),
            Home::Reg(r) => self.fmov_x_d(r, d),
            Home::Constant(_) => unreachable!(),
        }
    }
    fn input(&mut self, home: Home, tmp: u32) -> u32 {
        if let Home::Reg(r) = home {
            return r;
        }
        self.load(tmp, home);
        tmp
    }
    fn load(&mut self, r: u32, home: Home) {
        match home {
            Home::Reg(src) => self.mov_rr(r, src),
            Home::FReg(d) => self.fmov_x_d(r, d),
            Home::Stack(off) => self.load_sp_slot(r, off),
            Home::Constant(c) => self.mov_imm64(r, c as u64),
        }
    }
    fn store(&mut self, r: u32, home: Home) {
        match home {
            Home::Reg(dst) => self.mov_rr(dst, r),
            Home::FReg(d) => self.fmov_d_x(d, r),
            Home::Stack(off) => self.store_sp_slot(r, off),
            Home::Constant(_) => unreachable!(),
        }
    }
}

impl Aarch64Asm {
    // Spill arguments to an SP-relative array so later calls cannot clobber
    // them and the collector sees them as roots. Returns the bytes reserved.
    fn stage_args(&mut self, homes: &[Home]) -> u32 {
        let bytes = (homes.len() as u32 * 8).next_multiple_of(16);
        self.sub_sp(bytes);
        for (i, home) in homes.iter().enumerate() {
            let r = self.input(home.offset(bytes), X8);
            self.store_sp_slot(r, i as u32 * 8);
        }
        bytes
    }
}

#[derive(Clone, PartialEq)]
struct CSignature {
    params: Vec<CAbiType>,
    ret: CAbiType,
    /// Number of fixed parameters when the C prototype ends in `...`.
    variadic_fixed: Option<usize>,
}

struct CCallback {
    label: usize,
    func: FuncId,
    signature: CSignature,
}

/// Where AAPCS64 puts one argument. Multi-word values use consecutive registers or stack bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CPlace {
    Ignored,
    X { first: u32, words: u32 },
    D { first: u32, words: u32 },
    Stack { offset: u32, words: u32 },
    StackByte { offset: u32 },
    StackWord { offset: u32 },
}

fn is_indirect_struct(ty: &CAbiType) -> bool {
    matches!(ty, CAbiType::Struct(fields) if {
        let layout = c_struct_layout(fields, 8);
        layout.hfa_doubles.is_none() && layout.size > 16
    })
}

/// Bytes reserved for a struct in a marshaling buffer, which is zeroed in whole words.
fn c_struct_buffer_bytes(ty: &CAbiType) -> u32 {
    match ty {
        CAbiType::Struct(fields) => c_struct_layout(fields, 8).size.next_multiple_of(16) as u32,
        _ => 0,
    }
}

/// Assign C arguments to registers and stack. Returns the unrounded stack size.
/// Calls and callback trampolines share this so both directions agree.
fn place_c_args(
    os: Aarch64Os,
    params: &[CAbiType],
    variadic_fixed: Option<usize>,
) -> (Vec<CPlace>, u32) {
    let (mut next_x, mut next_d, mut stack) = (0, 0, 0u32);
    let places = params
        .iter()
        .enumerate()
        .map(|(i, ty)| {
            let (float, words) = match ty {
                CAbiType::Void => return CPlace::Ignored,
                CAbiType::Float => (true, 1),
                CAbiType::Struct(fields) => {
                    let layout = c_struct_layout(fields, 8);
                    match layout.hfa_doubles {
                        Some(doubles) => (true, doubles as u32),
                        // GCC and Clang pass an empty C struct as nothing at all.
                        None if layout.size == 0 => return CPlace::Ignored,
                        None if layout.size > 16 => (false, 1), // pointer to a caller-owned copy
                        None => (false, layout.size.div_ceil(8) as u32),
                    }
                }
                _ => (false, 1),
            };
            // Apple's `va_arg` only walks the stack, in 8-byte slots.
            if os == Aarch64Os::MacOs && variadic_fixed.is_some_and(|fixed| i >= fixed) {
                let offset = stack.next_multiple_of(8);
                stack = offset + 8 * words;
                return CPlace::Stack { offset, words };
            }
            let next = if float { &mut next_d } else { &mut next_x };
            if *next + words <= 8 {
                let first = *next;
                *next += words;
                return if float {
                    CPlace::D { first, words }
                } else {
                    CPlace::X { first, words }
                };
            }
            // Once one argument spills, later ones of its class may not use registers.
            *next = 8;
            // Apple packs fixed scalars on the stack at their natural size.
            if os == Aarch64Os::MacOs && *ty == CAbiType::Bool {
                let offset = stack;
                stack += 1;
                return CPlace::StackByte { offset };
            }
            if os == Aarch64Os::MacOs && *ty == CAbiType::Int32 {
                let offset = stack.next_multiple_of(4);
                stack = offset + 4;
                return CPlace::StackWord { offset };
            }
            let offset = stack.next_multiple_of(8);
            stack = offset + 8 * words;
            CPlace::Stack { offset, words }
        })
        .collect();
    (places, stack)
}

impl Aarch64Asm {
    fn mov_label_addr(&mut self, rd: u32, label: usize) {
        let code_offset = self.pos();
        self.emit(0x9000_0000 | rd);
        self.add_imm(rd, rd, 0);
        self.label_fixups.push((code_offset, label));
    }

    fn mov_cb_state_addr(&mut self, rd: u32) {
        let code_offset = self.pos();
        self.emit(0x9000_0000 | rd);
        self.add_imm(rd, rd, 0);
        self.cb_state_fixups.push(Aarch64Fixup {
            code_offset,
            target_offset: 0,
        });
    }

    // Both transfers clobber only X17, so argument and result registers survive.
    fn save_heap_registers(&mut self) {
        self.mov_cb_state_addr(X17);
        for (i, r) in HEAP_REGISTERS.into_iter().enumerate() {
            self.str(r, X17, i as u32 * 8);
        }
    }

    fn load_heap_registers(&mut self) {
        self.mov_cb_state_addr(X17);
        for (i, r) in HEAP_REGISTERS.into_iter().enumerate() {
            self.ldr(r, X17, i as u32 * 8);
        }
    }

    fn intern_c_callback(&mut self, func: FuncId, signature: CSignature) -> usize {
        if let Some(known) = self
            .c_callbacks
            .iter()
            .find(|c| c.func == func && c.signature == signature)
        {
            return known.label;
        }
        let label = self.label();
        self.c_callbacks.push(CCallback {
            label,
            func,
            signature,
        });
        label
    }

    fn add_offset(&mut self, rd: u32, rn: u32, bytes: u32) {
        let (hi, lo) = (bytes >> 12, bytes & 0xFFF);
        self.add_imm(rd, rn, lo);
        if hi != 0 {
            self.add_imm_lsl12(rd, rd, hi);
        }
    }

    // X0 = X0 != 0, reading only the low byte that `_Bool` defines.
    fn normalize_c_bool(&mut self) {
        self.emit(0x9240_1C00); // AND X0,X0,#0xff
        self.cmp_imm(X0, 0);
        self.cset(X0, CC_NE);
    }

    // marshal(record: X0, buffer: X1). The buffer is in a stack frame, so the
    // collector sees the C strings stored in it.
    fn marshal_clarity_struct_to_c(&mut self, rt: &RuntimeLabels, fields: &[CAbiType]) {
        let layout = c_struct_layout(fields, 8);
        self.stp_pre(X19, X20, SP, -16);
        self.mov_rr(X19, X0);
        self.mov_rr(X20, X1);
        // Clear exactly the struct: a callback result goes straight into C memory.
        let (size, words) = (layout.size as u32, layout.size as u32 / 8 * 8);
        for offset in (0..words).step_by(8) {
            self.str(XZR, X20, offset);
        }
        for offset in words..size {
            self.add_offset(X1, X20, offset);
            self.strb(XZR, X1, 0);
        }
        for (i, (field, &offset)) in fields.iter().zip(&layout.offsets).enumerate() {
            let offset = offset as u32;
            if *field == CAbiType::Void {
                continue;
            }
            self.ldr(X0, X19, i as u32 * 8);
            match field {
                CAbiType::Bool => {
                    self.cmp_imm(X0, 0);
                    self.cset(X0, CC_NE);
                    self.add_offset(X1, X20, offset);
                    self.strb(X0, X1, 0);
                }
                CAbiType::Int32 => {
                    self.add_offset(X1, X20, offset);
                    self.strw(X0, X1, 0);
                }
                CAbiType::Struct(nested) => {
                    self.add_offset(X1, X20, offset);
                    self.marshal_clarity_struct_to_c(rt, nested);
                }
                _ => {
                    if *field == CAbiType::Str {
                        self.bl(rt.str_to_cstr);
                    }
                    self.str(X0, X20, offset);
                }
            }
        }
        self.ldp_post(X19, X20, SP, 16);
    }

    // unmarshal(buffer: X0) -> X0 (new record)
    fn unmarshal_c_struct_to_clarity(&mut self, rt: &RuntimeLabels, fields: &[CAbiType]) {
        let layout = c_struct_layout(fields, 8);
        let slots = fields.len().max(1) as u32;
        self.stp_pre(X19, X20, SP, -16);
        self.mov_rr(X20, X0);
        self.mov_imm64(X0, u64::from(slots) * 8);
        self.bl(rt.alloc);
        self.mov_rr(X19, X0);
        // Nested allocations may collect, so no slot may hold a stale pointer.
        for slot in 0..slots {
            self.str(XZR, X19, slot * 8);
        }
        for (i, (field, &offset)) in fields.iter().zip(&layout.offsets).enumerate() {
            let offset = offset as u32;
            match field {
                CAbiType::Void => continue,
                CAbiType::Bool => {
                    self.add_offset(X0, X20, offset);
                    self.ldrb(X0, X0, 0);
                    self.cmp_imm(X0, 0);
                    self.cset(X0, CC_NE);
                }
                CAbiType::Int32 => {
                    self.add_offset(X0, X20, offset);
                    self.ldrsw(X0, X0, 0);
                }
                CAbiType::Struct(nested) => {
                    self.add_offset(X0, X20, offset);
                    self.unmarshal_c_struct_to_clarity(rt, nested);
                }
                _ => {
                    self.ldr(X0, X20, offset);
                    if *field == CAbiType::Str {
                        self.bl(rt.cstr_to_str);
                    }
                }
            }
            self.str(X0, X19, i as u32 * 8);
        }
        self.mov_rr(X0, X19);
        self.ldp_post(X19, X20, SP, 16);
    }

    // AAPCS64 call with Clarity arguments staged at [SP + 8 * i]. Leaves the Clarity result in X0.
    // Every live value is in X19..X28, D8..D15 or the frame, and the callee preserves those.
    fn c_call(
        &mut self,
        rt: &RuntimeLabels,
        os: Aarch64Os,
        library: &str,
        symbol: &str,
        CSignature {
            params,
            ret,
            variadic_fixed,
        }: &CSignature,
        has_callbacks: bool,
    ) {
        // [SP]: result buffer, then one buffer per struct argument, then the staged arguments.
        let mut buffer_bytes = c_struct_buffer_bytes(ret);
        let buffers: Vec<u32> = params
            .iter()
            .map(|ty| {
                let offset = buffer_bytes;
                buffer_bytes += c_struct_buffer_bytes(ty);
                offset
            })
            .collect();
        self.sub_sp(buffer_bytes);
        for (i, ty) in params.iter().enumerate() {
            let staged = buffer_bytes + i as u32 * 8;
            match ty {
                CAbiType::Str => {
                    self.load_sp_slot(X0, staged);
                    self.bl(rt.str_to_cstr);
                    self.store_sp_slot(X0, staged);
                }
                CAbiType::Struct(fields) => {
                    self.load_sp_slot(X0, staged);
                    self.add_offset(X1, SP, buffers[i]);
                    self.marshal_clarity_struct_to_c(rt, fields);
                    if is_indirect_struct(ty) {
                        self.add_offset(X0, SP, buffers[i]);
                        self.store_sp_slot(X0, staged);
                    }
                }
                _ => {}
            }
        }

        let (places, stack) = place_c_args(os, params, *variadic_fixed);
        let stack = stack.next_multiple_of(16);
        self.sub_sp(stack);
        let source = |i: usize| {
            let by_value =
                matches!(params[i], CAbiType::Struct(_)) && !is_indirect_struct(&params[i]);
            stack
                + if by_value {
                    buffers[i]
                } else {
                    buffer_bytes + i as u32 * 8
                }
        };
        for (i, place) in places.iter().enumerate() {
            match *place {
                CPlace::Stack { offset, words } => {
                    for word in 0..words {
                        self.load_sp_slot(X8, source(i) + word * 8);
                        self.store_sp_slot(X8, offset + word * 8);
                    }
                }
                CPlace::StackByte { offset } => {
                    self.load_sp_slot(X8, source(i));
                    self.add_offset(X9, SP, offset);
                    self.strb(X8, X9, 0);
                }
                CPlace::StackWord { offset } => {
                    self.load_sp_slot(X8, source(i));
                    self.add_offset(X9, SP, offset);
                    self.strw(X8, X9, 0);
                }
                _ => {}
            }
        }
        for (i, place) in places.iter().enumerate() {
            match *place {
                CPlace::X { first, words } => {
                    for word in 0..words {
                        self.load_sp_slot(first + word, source(i) + word * 8);
                    }
                }
                CPlace::D { first, words } => {
                    for word in 0..words {
                        self.load_sp_fslot(first + word, source(i) + word * 8);
                    }
                }
                _ => {}
            }
        }
        if is_indirect_struct(ret) {
            self.add_offset(X8, SP, stack);
        }
        if has_callbacks {
            self.save_heap_registers();
        }
        self.load_c_import(X16, library, symbol);
        self.blr(X16);
        if has_callbacks {
            self.load_heap_registers();
        }
        self.add_sp(stack);

        match ret {
            CAbiType::Bool => self.normalize_c_bool(),
            // C leaves the upper half of a 32-bit result undefined.
            CAbiType::Int32 => self.emit(0x9340_7C00), // SXTW X0,W0
            CAbiType::Float => self.fmov_x_d(X0, 0),
            CAbiType::Str => self.bl(rt.cstr_to_str),
            CAbiType::Struct(fields) => {
                self.for_each_result_word(ret, |a, float, word| {
                    if float {
                        a.store_sp_fslot(word, word * 8);
                    } else {
                        a.store_sp_slot(word, word * 8);
                    }
                });
                self.mov_rr(X0, SP);
                self.unmarshal_c_struct_to_clarity(rt, fields);
            }
            CAbiType::Void | CAbiType::Int | CAbiType::Ptr | CAbiType::Callback { .. } => {}
        }
        self.add_sp(buffer_bytes);
    }

    // Visit the registers (D or X, by index) that carry a struct result by value.
    fn for_each_result_word(
        &mut self,
        ret: &CAbiType,
        mut visit: impl FnMut(&mut Self, bool, u32),
    ) {
        let CAbiType::Struct(fields) = ret else {
            return;
        };
        let layout = c_struct_layout(fields, 8);
        let (float, words) = match layout.hfa_doubles {
            Some(doubles) => (true, doubles),
            None if layout.size <= 16 => (false, layout.size.div_ceil(8)),
            None => return,
        };
        for word in 0..words as u32 {
            visit(self, float, word);
        }
    }

    // AAPCS64 entry point that runs a Clarity function with the heap registers of the
    // enclosing C call. The frame keeps C's callee-saved registers and every converted
    // argument where the collector can see them.
    fn emit_c_callback(
        &mut self,
        rt: &RuntimeLabels,
        os: Aarch64Os,
        callback: &CCallback,
    ) -> Result<(), String> {
        const X_ARGS: u32 = 0; // X0..X7, reused as the result buffer
        const D_ARGS: u32 = 64; // D0..D7
        const SRET: u32 = 128;
        const D_SAVED: u32 = 144; // D8..D15
        const CLARITY_ARGS: u32 = 208;
        const C_STACK: u32 = 16; // from FP, above the saved FP and LR
        const X_SAVED: [(u32, u32); 5] =
            [(X19, X20), (X21, X22), (X23, X24), (X25, X26), (X27, X28)];

        let CCallback {
            label,
            func,
            signature:
                CSignature {
                    params,
                    ret,
                    variadic_fixed,
                },
        } = callback;
        let function = *self
            .func_labels
            .get(func)
            .ok_or_else(|| format!("unknown C callback function {func:?}"))?;
        let frame = CLARITY_ARGS + (params.len() as u32 * 8).next_multiple_of(16);

        self.bind(*label);
        self.stp_pre(FP, LR, SP, -16);
        self.mov_rr(FP, SP);
        for (a, b) in X_SAVED {
            self.stp_pre(a, b, SP, -16);
        }
        self.sub_sp(frame);
        for i in 0..8 {
            self.str(i, SP, X_ARGS + i * 8);
            self.store_sp_fslot(i, D_ARGS + i * 8);
            self.store_sp_fslot(8 + i, D_SAVED + i * 8);
        }
        self.str(X8, SP, SRET);
        self.load_heap_registers();

        let (places, _) = place_c_args(os, params, *variadic_fixed);
        for (i, (ty, place)) in params.iter().zip(places).enumerate() {
            let (base, offset) = match place {
                CPlace::Ignored => (SP, 0),
                CPlace::X { first, .. } => (SP, X_ARGS + first * 8),
                CPlace::D { first, .. } => (SP, D_ARGS + first * 8),
                CPlace::Stack { offset, .. }
                | CPlace::StackByte { offset }
                | CPlace::StackWord { offset } => (FP, C_STACK + offset),
            };
            self.add_offset(X0, base, offset);
            match ty {
                CAbiType::Void => self.mov_imm64(X0, 0),
                CAbiType::Bool => {
                    self.ldrb(X0, X0, 0);
                    self.normalize_c_bool();
                }
                CAbiType::Int32 => self.ldrsw(X0, X0, 0),
                CAbiType::Struct(fields) => {
                    if is_indirect_struct(ty) {
                        self.ldr(X0, X0, 0);
                    }
                    self.unmarshal_c_struct_to_clarity(rt, fields);
                }
                _ => {
                    self.ldr(X0, X0, 0);
                    if *ty == CAbiType::Str {
                        self.bl(rt.cstr_to_str);
                    }
                }
            }
            self.store_sp_slot(X0, CLARITY_ARGS + i as u32 * 8);
        }

        let overflow = params.len().saturating_sub(8) as u32;
        let overflow_bytes = (overflow * 8).next_multiple_of(16);
        self.sub_sp(overflow_bytes);
        for i in 0..overflow {
            self.load_sp_slot(X8, overflow_bytes + CLARITY_ARGS + (8 + i) * 8);
            self.store_sp_slot(X8, i * 8);
        }
        for i in 0..params.len().min(8) as u32 {
            self.load_sp_slot(i, overflow_bytes + CLARITY_ARGS + i * 8);
        }
        self.bl(function);
        self.add_sp(overflow_bytes);

        match ret {
            CAbiType::Bool => {
                self.cmp_imm(X0, 0);
                self.cset(X0, CC_NE);
            }
            CAbiType::Float => self.fmov_d_x(0, X0),
            CAbiType::Str => self.bl(rt.str_to_cstr),
            CAbiType::Struct(fields) => {
                if is_indirect_struct(ret) {
                    self.ldr(X1, SP, SRET);
                } else {
                    self.add_offset(X1, SP, X_ARGS);
                }
                self.marshal_clarity_struct_to_c(rt, fields);
                self.for_each_result_word(ret, |a, float, word| {
                    if float {
                        a.load_sp_fslot(word, X_ARGS + word * 8);
                    } else {
                        a.load_sp_slot(word, X_ARGS + word * 8);
                    }
                });
            }
            CAbiType::Void
            | CAbiType::Int
            | CAbiType::Int32
            | CAbiType::Ptr
            | CAbiType::Callback { .. } => {}
        }

        self.save_heap_registers();
        for i in 0..8 {
            self.load_sp_fslot(8 + i, D_SAVED + i * 8);
        }
        self.add_sp(frame);
        for (a, b) in X_SAVED.into_iter().rev() {
            self.ldp_post(a, b, SP, 16);
        }
        self.ldp_post(FP, LR, SP, 16);
        self.ret();
        Ok(())
    }
}

struct Layout {
    values: Vec<Home>,
    slots: Vec<Home>,
    saved: Vec<u32>,
    saved_fp: Vec<u32>,
    float_consts: Vec<(u32, u64)>,
    int_consts: BTreeMap<i64, u32>,
    bytes: u32,
    reciprocals: BTreeMap<u64, u32>,
    mod_divisors: BTreeMap<u64, u32>,
}

fn constants_and_uses(f: &IrFunction) -> (HashMap<VReg, i64>, Vec<usize>) {
    let vreg_count = f.vreg_types.len();

    let mut total_uses = vec![0usize; vreg_count];
    let mut consts: HashMap<VReg, i64> = HashMap::new();
    for blk in &f.blocks {
        for inst in &blk.insts {
            aarch64_inst_operands(inst, |v| {
                if let Some(u) = total_uses.get_mut(v.0 as usize) {
                    *u += 1;
                }
            });
            if let IrInst::ConstInt { dst, value } = *inst {
                consts.insert(dst, value);
            } else if let IrInst::ConstFloat { dst, bits } = *inst {
                consts.insert(dst, bits as i64);
            } else if let IrInst::ConstBool { dst, value } = *inst {
                consts.insert(dst, i64::from(value));
            } else if let IrInst::UnaryOp {
                dst,
                op: IrUnaryOp::Neg,
                src,
            } = *inst
                && let Some(c) = consts.get(&src)
            {
                consts.insert(
                    dst,
                    if f.vreg_types[src.0 as usize] == IrType::Float {
                        *c ^ i64::MIN
                    } else {
                        c.wrapping_neg()
                    },
                );
            }
        }
        match blk.term {
            IrTerminator::Branch { cond: v, .. } | IrTerminator::Return(Some(v)) => {
                if let Some(u) = total_uses.get_mut(v.0 as usize) {
                    *u += 1;
                }
            }
            _ => {}
        }
    }

    (consts, total_uses)
}

fn allocate(f: &IrFunction, constants: &HashMap<VReg, i64>, uses: &[usize]) -> Layout {
    // Only reuse a volatile register within one block, between helper calls.
    let n = f.vreg_types.len();
    let mut first = vec![usize::MAX; n];
    let mut last = vec![0; n];
    let mut barriers = Vec::new();
    let mut divisors = Vec::new();
    let mut mod_divs = Vec::new();
    let mut aliases = vec![None; n];
    let mut nonlocal = vec![false; n];
    let mut heat = vec![0; f.slots.len()];
    let loops = super::x86_64::loop_blocks(f);
    let mut local_uses = vec![0; n];
    let mut pos = 0;
    for v in &f.param_vregs {
        first[v.0 as usize] = 0;
    }
    for (i, b) in f.blocks.iter().enumerate() {
        let block_start = pos;
        for inst in &b.insts {
            pos += 1;
            if loops[i]
                && let IrInst::BinOp {
                    op: op @ (IrBinOp::Div | IrBinOp::Mod),
                    rhs,
                    ..
                } = inst
                && f.vreg_types[rhs.0 as usize] != IrType::Float
                && let Some(d) = constants.get(rhs).map(|d| d.unsigned_abs())
                && d > 1
                && !d.is_power_of_two()
            {
                divisors.push(d);
                if *op == IrBinOp::Mod {
                    mod_divs.push(d);
                }
            }
            use IrInst::*;
            match inst {
                LoadSlot { slot, .. } | StoreSlot { slot, .. } => {
                    heat[slot.0 as usize] += super::x86_64::loop_weight(&b.label, loops[i])
                }
                ConstInt { .. }
                | ConstBool { .. }
                | ConstStr { .. }
                | ConstFloat { .. }
                | Select { .. }
                | ListGetOrDefault { .. }
                | BitcastFloatToInt { .. }
                | BitcastIntToFloat { .. }
                | Copy { .. }
                | UnaryOp { .. }
                | Clamp { .. }
                | AssertNonZero { .. }
                | AssertInBounds { .. }
                | BoolToStr { .. }
                | LoadField { .. }
                | ListLen { .. }
                | CMemRead { .. }
                | CMemWrite { .. }
                | Nop => {}
                BinOp { lhs, .. } if f.vreg_types[lhs.0 as usize] != IrType::Str => {}
                _ => barriers.push(pos),
            }
            if let Some(v) = inst.dst() {
                first[v.0 as usize] = pos;
                local_uses[v.0 as usize] = 0;
            }
            aarch64_inst_operands(inst, |v| {
                let k = v.0 as usize;
                local_uses[k] += 1;
                nonlocal[k] |= first[k] > pos || first[k] < block_start;
                last[k] = pos;
            });
        }
        pos += 1;
        if let IrTerminator::Return(Some(v)) | IrTerminator::Branch { cond: v, .. } = b.term {
            nonlocal[v.0 as usize] |=
                first[v.0 as usize] > pos || first[v.0 as usize] < block_start;
            last[v.0 as usize] = pos;
        }
        pos += 1;
        barriers.push(pos);
        // Coalesce local uses only when they consume the slot before its
        // next write. A value used outside the block needs its own snapshot.
        let mut writes = HashMap::new();
        for (j, inst) in b.insts.iter().enumerate().rev() {
            if let IrInst::BinOp { dst, .. } = *inst
                && (super::x86_64::fused_comparison(f, b, j, uses)
                    || super::x86_64::parity_test(&b.insts[j..], uses, |v, c| {
                        constants.get(&v) == Some(&c)
                    })
                    .is_some())
            {
                first[dst.0 as usize] = usize::MAX;
            }
            match *inst {
                IrInst::StoreSlot { slot, val } => {
                    let next = writes.insert(slot, block_start + j + 1).unwrap_or(pos);
                    if j > 0
                        && uses[val.0 as usize] == local_uses[val.0 as usize]
                        && last[val.0 as usize] < next
                        && matches!(b.insts[j - 1], IrInst::BinOp { dst, .. } | IrInst::Select { dst, .. } if dst == val)
                    {
                        aliases[val.0 as usize] = Some(slot);
                    }
                }
                IrInst::LoadSlot { slot, dst } => {
                    let k = dst.0 as usize;
                    if uses[k] == local_uses[k]
                        && last[k] > first[k]
                        && last[k] <= *writes.get(&slot).unwrap_or(&pos)
                    {
                        aliases[k] = Some(slot);
                    }
                }
                _ => {}
            }
        }
    }
    let mut saved = Vec::new();
    let mut saved_fp = Vec::new();
    let mut bytes = 0;
    let mut stack_until = Vec::new();
    let mut permanent = |start, end, float: bool| {
        let r = X19 + saved.len() as u32;
        if !float && r <= X25 {
            saved.push(r);
            Home::Reg(r)
        } else {
            // Values arrive in start order. Slots and cross-block values
            // stay live across back edges and need permanent homes.
            let slot = stack_until
                .iter()
                .position(|&last| last < start)
                .unwrap_or_else(|| {
                    bytes += 8;
                    stack_until.push(end);
                    stack_until.len() - 1
                });
            stack_until[slot] = end;
            Home::Stack(slot as u32 * 8)
        }
    };
    let mut permanent_fp = || -> Option<u32> {
        let d = 8 + saved_fp.len() as u32;
        if d <= 15 {
            saved_fp.push(d);
            Some(d)
        } else {
            None
        }
    };
    let mut slots = vec![Home::Stack(0); heat.len()];
    let mut order: Vec<_> = (0..slots.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(heat[i]));
    for i in order {
        if heat[i] > 0 {
            if f.slots[i].1 == IrType::Float
                && let Some(d) = permanent_fp()
            {
                slots[i] = Home::FReg(d);
            } else {
                slots[i] = permanent(0, usize::MAX, f.slots[i].1 == IrType::Float);
            }
        }
    }
    // Hoist loop-used float constants (deduplicated by IEEE-754 bit pattern)
    // into remaining callee-saved D8..D15 registers.
    let mut large_ints = BTreeMap::<i64, Vec<usize>>::new();
    let mut loop_float_const_uses: BTreeMap<u64, (usize, Vec<usize>)> = BTreeMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        if !loops[bi] {
            continue;
        }
        for inst in &b.insts {
            aarch64_inst_operands(inst, |v| {
                let idx = v.0 as usize;
                if f.vreg_types.get(idx) == Some(&IrType::Int)
                    && let Some(&c) = constants.get(&v)
                    && c.unsigned_abs() >= 4096
                    && !matches!(inst,IrInst::BinOp{op:IrBinOp::Div|IrBinOp::Mod,rhs,..} if *rhs==v)
                {
                    large_ints.entry(c).or_default().push(idx);
                }
                if f.vreg_types.get(idx) == Some(&IrType::Float)
                    && let Some(&bits) = constants.get(&v)
                {
                    let entry = loop_float_const_uses
                        .entry(bits as u64)
                        .or_insert((0, Vec::new()));
                    entry.0 += 1;
                    if !entry.1.contains(&idx) {
                        entry.1.push(idx);
                    }
                }
            });
        }
    }
    let mut values = vec![Home::Stack(0); n];
    let mut float_consts = Vec::new();
    let mut cf_order: Vec<(u64, usize, Vec<usize>)> = loop_float_const_uses
        .into_iter()
        .map(|(bits, (cnt, idxs))| (bits, cnt, idxs))
        .collect();
    cf_order.sort_by_key(|&(_, cnt, _)| std::cmp::Reverse(cnt));
    let mut hoisted_fp_consts: HashMap<usize, u32> = HashMap::new();
    for (bits, _, idxs) in cf_order {
        if let Some(d) = permanent_fp() {
            float_consts.push((d, bits));
            for idx in idxs {
                hoisted_fp_consts.insert(idx, d);
            }
        }
    }
    let mut order: Vec<_> = (0..n).collect();
    order.sort_by_key(|&i| first[i]);
    let mut until = [None; 7];
    let mut fp_until = [None; 22]; // volatile D16..D31 and D2..D7
    for i in order {
        if let Some(&d) = hoisted_fp_consts.get(&i) {
            values[i] = Home::FReg(d);
            continue;
        }
        if let Some(&v) = constants.get(&VReg(i as u32)) {
            values[i] = Home::Constant(v);
            continue;
        }
        if let Some(slot) = aliases[i]
            && matches!(slots[slot.0 as usize], Home::Reg(_) | Home::FReg(_))
        {
            values[i] = slots[slot.0 as usize];
            continue;
        }
        let start = first[i];
        if start == usize::MAX {
            continue;
        }
        let end = last[i].max(start);
        let next = barriers.partition_point(|&p| p < start);
        let local_no_barrier =
            !nonlocal[i] && last[i] >= start && barriers.get(next).is_none_or(|&b| b > end);
        let mut saved_home = || {
            if nonlocal[i] || last[i] < start {
                permanent(0, usize::MAX, f.vreg_types[i] == IrType::Float)
            } else {
                permanent(start, end, f.vreg_types[i] == IrType::Float)
            }
        };
        if f.vreg_types[i] == IrType::Float {
            if local_no_barrier
                && let Some(j) = fp_until.iter().position(|t| t.is_none_or(|p| p < start))
            {
                fp_until[j] = Some(end);
                values[i] = Home::FReg(if j < 16 { 16 + j as u32 } else { j as u32 - 14 });
            } else if let Some(d) = permanent_fp() {
                values[i] = Home::FReg(d);
            } else {
                values[i] = saved_home();
            }
            continue;
        }
        if local_no_barrier && let Some(j) = until.iter().position(|t| t.is_none_or(|p| p < start))
        {
            until[j] = Some(end);
            values[i] = Home::Reg(X9 + j as u32);
        } else {
            values[i] = saved_home();
        }
    }
    let mut reciprocals = BTreeMap::new();
    for d in divisors {
        let r = X19 + saved.len() as u32;
        if r > X25 {
            break;
        }
        if let std::collections::btree_map::Entry::Vacant(entry) = reciprocals.entry(d) {
            entry.insert(r);
            saved.push(r);
        }
    }
    let mut mod_divisors = BTreeMap::new();
    for d in mod_divs {
        let r = X19 + saved.len() as u32;
        if r > X25 {
            break;
        }
        if let std::collections::btree_map::Entry::Vacant(entry) = mod_divisors.entry(d) {
            entry.insert(r);
            saved.push(r);
        }
    }
    let mut int_consts = BTreeMap::new();
    let mut ranked: Vec<_> = large_ints.into_iter().collect();
    ranked.sort_by_key(|(_, uses)| std::cmp::Reverse(uses.len()));
    for (c, uses) in ranked {
        let r = X19 + saved.len() as u32;
        if r > X25 {
            break;
        }
        saved.push(r);
        int_consts.insert(c, r);
        for i in uses {
            values[i] = Home::Reg(r);
        }
    }
    Layout {
        int_consts,
        reciprocals,
        mod_divisors,
        values,
        slots,
        saved,
        saved_fp,
        float_consts,
        bytes,
    }
}

fn reciprocal(magnitude: u64) -> (u64, u32) {
    let mut shift = magnitude.ilog2();
    // Rounded-up reciprocal with enough precision for |MIN|. SMULH
    // treats bit 63 as negative, so add back x when that bit is set.
    let mut magic = (1u128 << (64 + shift)).div_ceil(magnitude as u128) as u64;
    while shift > 0 && magic & 1 == 0 {
        magic >>= 1;
        shift -= 1;
    }
    (magic, shift)
}
impl Aarch64Asm {
    fn advance_states(&mut self, states: &[u32], shift: u32) {
        for &r in states {
            self.emit(0x9b00_0000 | (X2 << 16) | (X3 << 10) | (r << 5) | r); // madd
        }
        for (i, &r) in states.iter().enumerate() {
            self.emit(0x9bc0_7c00 | (X8 << 16) | (r << 5) | (X13 + i as u32));
        }
        for (i, &r) in states.iter().enumerate() {
            let q = X13 + i as u32;
            if shift != 0 {
                self.shift_right(q, q, shift, false);
            }
            self.msub(r, q, X4, r);
            self.add_rr(X5, X5, r);
        }
    }
    fn mod_sum(&mut self, f: super::x86_64::Recurrence) {
        let done = self.label();
        let tail = self.label();
        self.mov_imm64(X5, 0);
        self.cmp_imm(X1, 0);
        self.b_cond(CC_LE, done);
        let (magic, shift) = f.reciprocal();
        self.mov_imm64(X8, magic);
        self.mov_imm64(X4, f.modulus as u64);
        self.mov_imm64(X2, f.mul as u64);
        self.mov_imm64(X3, f.add as u64);
        if f.modulus <= super::x86_64::SIMD_LIMIT {
            self.cmp_imm(X1, 16);
            self.b_cond(CC_LT, tail);
            self.vector_sum(f, shift);
        } else {
            self.cmp_imm(X1, 4);
            self.b_cond(CC_LT, tail);
            for r in [X9, X10, X11, X0] {
                self.advance_states(&[X0], shift);
                if r != X0 {
                    self.mov_rr(r, X0);
                }
            }
            let jump = f.advance(4);
            self.mov_imm64(X2, jump.mul as u64);
            self.mov_imm64(X3, jump.add as u64);
            let check = self.label();
            let lp = self.label();
            self.b(check);
            self.bind(lp);
            self.advance_states(&[X9, X10, X11, X0], shift);
            self.bind(check);
            self.sub_imm(X1, X1, 4);
            self.cmp_imm(X1, 4);
            self.b_cond(CC_GE, lp);
            self.mov_imm64(X2, f.mul as u64);
            self.mov_imm64(X3, f.add as u64);
        }
        self.bind(tail);
        self.cbz(X1, done);
        let scalar = self.label();
        self.bind(scalar);
        self.advance_states(&[X0], shift);
        self.sub_imm(X1, X1, 1);
        self.cbnz(X1, scalar);
        self.bind(done);
    }
    fn vector_sum(&mut self, f: super::x86_64::Recurrence, shift: u32) {
        self.sub_sp(32);
        for i in (0..4).step_by(2) {
            self.emit(0x6d00_0000 | (i << 15) | ((9 + i) << 10) | (SP << 5) | (8 + i));
        }
        for i in 0..8 {
            self.advance_states(&[X0], shift);
            self.emit(0x9e62_0000 | i); // scvtf Di,X0
            self.advance_states(&[X0], shift);
            self.emit(0x9e62_001c);
            self.emit(0x6e18_0400 | (28 << 5) | i); // ins Vi.d[1],V28.d[0]
        }
        for (i, c) in f.constants(16).into_iter().enumerate() {
            self.mov_imm64(X9, c.to_bits());
            self.emit(0x4e08_0c00 | (X9 << 5) | (16 + i as u32));
        }
        self.sub_imm(X1, X1, 16);
        self.shift_right(X9, X1, 4, false);
        self.mov_imm64(X12, 16);
        self.msub(X1, X9, X12, X1);
        let finish = self.label();
        self.cbz(X9, finish);
        let chunk = self.label();
        self.bind(chunk);
        self.mov_imm64(X10, 4096);
        self.cmp_rr(X9, X10);
        self.csel(X10, X9, X10, CC_LT);
        self.sub_rr(X9, X9, X10);
        for i in 8..12 {
            self.emit(0x6e20_1c00 | (i << 16) | (i << 5) | i);
        }
        let lp = self.label();
        self.bind(lp);
        // Four pairs at a time leave room for both independent FMLAs.
        for base in [0, 4] {
            for i in 0..4 {
                self.emit(0x4ea0_1c00 | (20 << 16) | (20 << 5) | (21 + i)); // q = beta
                self.emit(0x4ea0_1c00 | (17 << 16) | (17 << 5) | (25 + i)); // t = b
            }
            for i in 0..4 {
                self.emit(0x4e60_cc00 | (19 << 16) | ((base + i) << 5) | (21 + i));
                self.emit(0x4e60_cc00 | (16 << 16) | ((base + i) << 5) | (25 + i));
            }
            for i in 0..4 {
                self.emit(0x4e61_9800 | ((21 + i) << 5) | (21 + i)); // frintm
            }
            for i in 0..4 {
                self.emit(0x4ee0_cc00 | (18 << 16) | ((21 + i) << 5) | (25 + i));
            }
            for i in 0..4 {
                self.emit(0x4ea0_1c00 | ((25 + i) << 16) | ((25 + i) << 5) | (base + i));
                self.emit(0x4e60_d400 | ((25 + i) << 16) | ((8 + i) << 5) | (8 + i));
            }
        }
        self.sub_imm(X10, X10, 1);
        self.cbnz(X10, lp);
        for stride in [2, 1] {
            for d in 8..8 + stride {
                self.emit(0x4e60_d400 | ((d + stride) << 16) | (d << 5) | d);
            }
        }
        self.emit(0x7e70_d908); // faddp d8,v8.2d
        self.emit(0x9e78_010b);
        self.add_rr(X5, X5, X11);
        self.cbnz(X9, chunk);
        self.bind(finish);
        self.emit(0x5e18_04e0); // dup d0,v7.d[1]
        self.emit(0x9e78_0000);
        for i in (0..4).step_by(2) {
            self.emit(0x6d40_0000 | (i << 15) | ((9 + i) << 10) | (SP << 5) | (8 + i));
        }
        self.add_sp(32);
    }
    fn shift_right(&mut self, rd: u32, rn: u32, n: u32, signed: bool) {
        let base = if signed { 0x9340_FC00 } else { 0xD340_FC00 };
        self.emit(base | (n << 16) | (rn << 5) | rd);
    }
    fn constant_division(&mut self, out: u32, x: u32, d: i64, remainder: bool, non_negative: bool) {
        let magnitude = d.unsigned_abs();
        let shift = magnitude.ilog2();
        if non_negative && d > 0 {
            if magnitude == 1 {
                if remainder {
                    self.mov_imm64(out, 0);
                } else {
                    self.mov_rr(out, x);
                }
                return;
            } else if magnitude.is_power_of_two() {
                if !remainder {
                    return self.shift_right(out, x, shift, false);
                }
                self.shift_right(X2, x, shift, false);
            } else {
                let (magic, shift) = reciprocal(magnitude);
                let multiplier = if let Some(&r) = self.reciprocals.get(&magnitude) {
                    r
                } else {
                    self.mov_imm64(X1, magic);
                    X1
                };
                // UMULH X2, x, multiplier: exact unsigned high product for 0 <= x <= i64::MAX.
                self.emit(0x9BC0_7C00 | (multiplier << 16) | (x << 5) | X2);
                if shift != 0 {
                    self.shift_right(X2, X2, shift, false);
                }
            }
        } else if magnitude == 1 {
            self.mov_rr(X2, x);
        } else if magnitude == 2 {
            self.emit(0x8B40_FC00 | (x << 16) | (x << 5) | X2);
            if d == 2 && !remainder {
                return self.shift_right(out, X2, 1, true);
            }
            self.shift_right(X2, X2, 1, true);
        } else if magnitude.is_power_of_two() {
            self.shift_right(X2, x, 63, true);
            self.shift_right(X2, X2, 64 - shift, false);
            self.add_rr(X2, X2, x);
            self.shift_right(X2, X2, shift, true);
        } else {
            let (magic, shift) = reciprocal(magnitude);
            let multiplier = if let Some(&r) = self.reciprocals.get(&magnitude) {
                r
            } else {
                self.mov_imm64(X1, magic);
                X1
            };
            self.emit(0x9B40_7C00 | (multiplier << 16) | (x << 5) | X2);
            if magic >> 63 != 0 {
                self.add_rr(X2, X2, x);
            }
            if shift != 0 {
                self.shift_right(X2, X2, shift, true);
            }
            // ADD X2, X2, x, LSR #63 corrects negative dividends toward zero.
            self.emit(0x8B40_FC00 | (x << 16) | (X2 << 5) | X2);
        }
        if remainder {
            let div_reg = if let Some(&r) = self.mod_divisors.get(&magnitude) {
                r
            } else {
                self.mov_imm64(X1, magnitude);
                X1
            };
            self.msub(out, X2, div_reg, x);
        } else if d < 0 {
            self.sub_rr(out, XZR, X2);
        } else {
            self.mov_rr(out, X2);
        }
    }
    fn float_binary(
        &mut self,
        op: IrBinOp,
        dst: Home,
        lhs: Home,
        rhs: Home,
        fuse: bool,
    ) -> Result<Option<u32>, String> {
        use IrBinOp::*;
        let dn = self.finput(lhs, 0);
        let dm = self.finput(rhs, 1);
        let base = match op {
            Add => 0x1E60_2800,
            Sub => 0x1E60_3800,
            Mul => 0x1E60_0800,
            Div => 0x1E60_1800,
            _ => {
                let cc = match op {
                    Eq => CC_EQ,
                    Neq => CC_NE,
                    Lt => CC_MI,
                    Lte => CC_LS,
                    Gt => CC_GT,
                    Gte => CC_GE,
                    _ => return Err("unsupported float operation".into()),
                };
                self.emit(0x1E60_2000 | (dm << 16) | (dn << 5)); // FCMP Dn, Dm
                if fuse {
                    return Ok(Some(cc));
                }
                let rd = dst.reg(X3);
                self.cset(rd, cc);
                self.store(rd, dst);
                return Ok(None);
            }
        };
        let dd = dst.freg(0);
        self.emit(base | (dm << 16) | (dn << 5) | dd);
        self.fstore(dd, dst);
        Ok(None)
    }
    fn binary(
        &mut self,
        op: IrBinOp,
        dst: Home,
        mut lhs: Home,
        mut rhs: Home,
        fuse: bool,
        lhs_non_negative: bool,
    ) -> Option<u32> {
        use IrBinOp::*;
        if matches!(lhs, Home::Constant(_)) && matches!(op, Add | Mul | Eq | Neq) {
            std::mem::swap(&mut lhs, &mut rhs);
        }
        let a = self.input(lhs, X0);
        let rd = dst.reg(X3);
        let small = match rhs {
            Home::Constant(c @ -4095..=4095) => Some(c),
            _ => None,
        };
        let cc = match op {
            Eq => Some(CC_EQ),
            Neq => Some(CC_NE),
            Lt => Some(CC_LT),
            Lte => Some(CC_LE),
            Gt => Some(CC_GT),
            Gte => Some(CC_GE),
            _ => None,
        };
        if let Some(cc) = cc {
            match small {
                Some(c) if c < 0 => self.emit(0xB100_001F | ((-c as u32) << 10) | (a << 5)),
                Some(c) => self.cmp_imm(a, c as u32),
                None => {
                    let b = self.input(rhs, X1);
                    self.cmp_rr(a, b);
                }
            }
            if fuse {
                return Some(cc);
            }
            self.cset(rd, cc);
        } else if matches!(op, Add | Sub)
            && let Some(c) = small
        {
            if (op == Sub) ^ (c < 0) {
                self.sub_imm(rd, a, c.unsigned_abs() as u32)
            } else {
                self.add_imm(rd, a, c.unsigned_abs() as u32)
            }
        } else if op == Mul
            && let Home::Constant(c @ (3 | 5 | 7 | 9)) = rhs
        {
            if c == 7 {
                self.emit(0xD37D_F000 | (a << 5) | X2);
                self.sub_rr(rd, X2, a);
            } else {
                self.emit(
                    0x8B00_0000 | (a << 16) | ((c - 1).trailing_zeros() << 10) | (a << 5) | rd,
                );
            }
        } else if op == Mul
            && let Home::Constant(c) = rhs
            && (c as u64).is_power_of_two()
        {
            let n = c.trailing_zeros();
            self.emit(0xD340_0000 | (((64 - n) & 63) << 16) | ((63 - n) << 10) | (a << 5) | rd);
        } else if matches!(op, Div | Mod)
            && let Home::Constant(d) = rhs
            && d != 0
        {
            self.constant_division(rd, a, d, op == Mod, lhs_non_negative);
        } else {
            let b = self.input(rhs, X1);
            match op {
                Add => self.add_rr(rd, a, b),
                Sub => self.sub_rr(rd, a, b),
                Mul => self.mul_rr(rd, a, b),
                Div => self.sdiv(rd, a, b),
                Mod => {
                    self.sdiv(X2, a, b);
                    self.msub(rd, X2, b, a);
                }
                And => self.and_rr(rd, a, b),
                Or => self.orr_rr(rd, a, b),
                _ => unreachable!(),
            }
        }
        self.store(rd, dst);
        None
    }
}

pub fn compile_aarch64(program: &IrProgram, os: Aarch64Os) -> Result<CompiledAarch64, String> {
    let h = RuntimeNeeds::used_by(program, NativeTarget::Aarch64)?;
    let mut rodata = Vec::new();
    let string_offs: Vec<usize> = program
        .strings
        .iter()
        .enumerate()
        .map(|(i, s)| {
            if h.strings.contains(&(i as u32)) {
                push_string(&mut rodata, s)
            } else {
                0
            }
        })
        .collect();
    let true_off = if h.bool_to_str {
        push_string(&mut rodata, "true")
    } else {
        0
    };
    let false_off = if h.bool_to_str {
        push_string(&mut rodata, "false")
    } else {
        0
    };
    let mut asm = Aarch64Asm::new();
    for f in program
        .functions
        .iter()
        .filter(|f| h.functions.contains(&f.id))
    {
        let lbl = asm.label();
        if asm.func_labels.insert(f.id, lbl).is_some() {
            return Err(format!("duplicate function id {:?}", f.id));
        }
    }

    // Entry stub `_start` at offset 0: initialize heap registers, call entry, exit.
    let entry_offset = asm.pos();

    let scheduled: Vec<_> = program
        .functions
        .iter()
        .filter(|f| h.functions.contains(&f.id))
        .map(|f| {
            let f = super::x86_64::schedule_selects(f);
            let (constants, uses) = constants_and_uses(&f);
            let reclaim = can_reclaim_arena(&f, &uses);
            let resets = super::x86_64::arena_blocks(&f, &uses);
            (f, constants, uses, reclaim, resets)
        })
        .collect();
    if h.host_std {
        // Save envp before anything can clobber it. X19 survives heap setup.
        match os {
            Aarch64Os::Linux => {
                // The kernel leaves [argc, argv.., NULL, envp..] at SP.
                asm.ldr(X19, SP, 0);
                asm.mov_imm64(X9, 8);
                asm.mul_rr(X19, X19, X9);
                asm.add_imm(X9, SP, 16);
                asm.add_rr(X19, X19, X9);
            }
            Aarch64Os::MacOs => asm.mov_rr(X19, X2), // LC_MAIN(argc, argv, envp, apple)
        }
    }
    if h.alloc {
        asm.mov_imm64(X27, 0);
        if scheduled
            .iter()
            .any(|(_, _, _, reclaim, resets)| *reclaim || resets.iter().any(|b| b.save))
        {
            asm.mov_imm64(X1, ARENA_BYTES + PAGE_BYTES);
            map_pages(&mut asm, os);
            asm.add_imm_lsl12(X28, X0, (ARENA_BYTES >> 12) as u32);
            asm.str(X0, X28, ARENA_BASE);
        } else {
            asm.sub_sp(if h.host_std { 48 } else { 32 });
            asm.mov_rr(X28, SP);
            asm.str(XZR, X28, ARENA_BASE);
        }
        if h.host_std {
            asm.str(X19, X28, ENVP);
            asm.str(XZR, X28, HOST_WFD);
        }
        asm.str(XZR, X28, SLABS);
        asm.mov_rr(X8, SP);
        asm.str(X8, X28, STACK_TOP);
    }
    if h.c_callbacks {
        asm.save_heap_registers();
    }

    let entry_id = program.entry.ok_or("missing entry function")?;
    let entry_lbl = *asm
        .func_labels
        .get(&entry_id)
        .ok_or("unknown entry function")?;
    asm.bl(entry_lbl);
    if program.func(entry_id).return_type == IrType::Int {
        // The result is already the exit status. The no-op keeps the image size.
        asm.emit(0xAA00_03E0); // MOV X0,X0
    } else {
        asm.mov_imm64(X0, 0);
    }
    // A C library may have started threads, which only exit_group ends.
    asm.syscall(os, if h.c_ffi { 94 } else { 93 }, 1); // exit(X0)

    let rt = emit_runtime(&mut asm, os, &mut rodata, &h);

    let mut ir_inst_count = 0usize;
    for (scheduled, consts, total_uses, reclaim, resets) in scheduled {
        let f = scheduled.as_ref();
        let f_lbl = asm.func_labels[&f.id];
        asm.bind(f_lbl);
        let recursive_lookup =
            branching_recursion(f).then(|| emit_recursive_cache(&mut asm, f.params.len() as u32));
        let layout = allocate(f, &consts, &total_uses);
        let non_neg = super::x86_64::non_negative_vregs(f);
        let value = |v: VReg| layout.values[v.0 as usize];
        let slot_home = |s: SlotId| layout.slots[s.0 as usize];
        let saved_fp_off = layout.bytes + 8 * layout.saved.len() as u32;
        let saved_arena_off = saved_fp_off + 8 * layout.saved_fp.len() as u32;
        let watermark = saved_arena_off + 8 * u32::from(reclaim);
        let frame_size =
            (watermark + 8 * u32::from(resets.iter().any(|b| b.save))).next_multiple_of(16);
        asm.stp_pre(FP, LR, SP, -16);
        asm.mov_rr(FP, SP);
        asm.sub_sp(frame_size);
        for (i, &r) in layout.saved.iter().enumerate() {
            asm.store_sp_slot(r, layout.bytes + i as u32 * 8);
        }
        for (i, &d) in layout.saved_fp.iter().enumerate() {
            asm.store_sp_fslot(d, saved_fp_off + i as u32 * 8);
        }
        for (&d, &r) in &layout.reciprocals {
            asm.mov_imm64(r, reciprocal(d).0);
        }
        for (&d, &r) in &layout.mod_divisors {
            asm.mov_imm64(r, d);
        }
        for (&c, &r) in &layout.int_consts {
            asm.mov_imm64(r, c as u64);
        }
        for &(d, bits) in &layout.float_consts {
            asm.mov_imm64(X8, bits);
            asm.fmov_d_x(d, X8);
        }
        asm.reciprocals = layout.reciprocals;
        asm.mod_divisors = layout.mod_divisors;
        if reclaim {
            asm.store_sp_slot(X27, saved_arena_off);
        }
        let body = asm.label();
        asm.bind(body);
        if reclaim {
            let active = asm.label();
            asm.cbnz(X27, active);
            asm.ldr(X27, X28, ARENA_BASE);
            asm.bind(active);
        }
        for (i, &pv) in f.param_vregs.iter().enumerate() {
            if i < 8 {
                asm.store(i as u32, value(pv));
            } else {
                asm.load_fp_slot(X8, 16 + (i as u32 - 8) * 8);
                asm.store(X8, value(pv));
            }
        }
        let mut block_labels: HashMap<BlockId, usize> = HashMap::new();
        for blk in &f.blocks {
            let lbl = asm.label();
            block_labels.insert(blk.id, lbl);
        }

        let order = super::x86_64::emission_order(f);
        let mut append_stubs = Vec::new();
        let edges = super::x86_64::back_edges(f, &order);
        'blocks: for (pos, &blk_idx) in order.iter().enumerate() {
            let blk = &f.blocks[blk_idx];
            if edges.iter().any(|&(head, _)| head == pos) {
                asm.align_loop();
            }
            asm.bind(block_labels[&blk.id]);
            if resets[blk_idx].save {
                asm.store_sp_slot(X27, watermark);
                let active = asm.label();
                asm.cbnz(X27, active);
                asm.ldr(X27, X28, ARENA_BASE);
                asm.bind(active);
            }
            if let Some(plan) = affine_loop(f, blk_idx, &total_uses, &consts) {
                emit_affine_accelerate(&mut asm, &plan, slot_home, value);
            }
            let next_block = order.get(pos + 1).map(|&i| f.blocks[i].id);
            let mut fused = None;
            let even_halves = super::x86_64::even_half_div_vregs(blk, f, &total_uses, |v, c| {
                consts.get(&v) == Some(&c)
            });
            let mut parity = false;
            let mut skip_until = 0;
            for (index, inst) in blk.insts.iter().enumerate() {
                let last = index + 1 == blk.insts.len();
                ir_inst_count += 1;
                if index < skip_until {
                    continue;
                }
                if let Some(val) =
                    super::x86_64::fused_print_float(&blk.insts[index..], &total_uses)
                {
                    asm.load(X0, value(val));
                    asm.bl(rt.print_float);
                    skip_until = index + 2;
                    continue;
                }
                if let Some(val) = super::x86_64::fused_print_int(&blk.insts[index..], &total_uses)
                {
                    asm.load(X0, value(val));
                    asm.bl(rt.print_int);
                    skip_until = index + 2;
                    continue;
                }
                if let Some(x) =
                    super::x86_64::parity_test(&blk.insts[index..], &total_uses, |v, c| {
                        consts.get(&v) == Some(&c)
                    })
                {
                    let r = asm.input(value(x), X0);
                    asm.emit(0xF240_001F | (r << 5));
                    parity = true;
                    continue;
                }
                match *inst {
                    IrInst::ConstInt { .. }
                    | IrInst::ConstFloat { .. }
                    | IrInst::ConstBool { .. } => {}
                    IrInst::ConstStr { dst, .. } if total_uses[dst.0 as usize] == 0 => continue,
                    IrInst::ConstStr { dst, str_id } => {
                        let off = *string_offs
                            .get(str_id as usize)
                            .ok_or("unknown string id")?;
                        asm.mov_rodata_addr(X8, off);
                        asm.store(X8, value(dst));
                    }

                    IrInst::Copy { dst, src }
                    | IrInst::BitcastFloatToInt { dst, src }
                    | IrInst::BitcastIntToFloat { dst, src } => {
                        asm.load_and_store(value(src), value(dst))
                    }
                    IrInst::LoadSlot { dst, slot } => {
                        asm.load_and_store(slot_home(slot), value(dst))
                    }
                    IrInst::StoreSlot { slot, val } => {
                        asm.load_and_store(value(val), slot_home(slot))
                    }
                    IrInst::BinOp { dst, op, lhs, rhs } => {
                        let lhs_ty = f
                            .vreg_types
                            .get(lhs.0 as usize)
                            .copied()
                            .ok_or("unknown lhs vreg")?;
                        if lhs_ty == IrType::Str && matches!(op, IrBinOp::Eq | IrBinOp::Neq) {
                            asm.load(X0, value(lhs));
                            asm.load(X1, value(rhs));
                            asm.bl(rt.str_eq);
                            if op == IrBinOp::Neq {
                                asm.cmp_imm(X0, 0);
                                asm.cset(X0, CC_EQ);
                            }
                            asm.store(X0, value(dst));
                        } else if op == IrBinOp::Div && even_halves.contains(&dst) {
                            let a = asm.input(value(lhs), X0);
                            let rd = value(dst).reg(X3);
                            asm.shift_right(rd, a, 1, true);
                            asm.store(rd, value(dst));
                            fused = None;
                        } else {
                            let fuse = super::x86_64::fused_comparison(f, blk, index, &total_uses);
                            fused = if parity {
                                parity = false;
                                let cc = if op == IrBinOp::Eq { CC_EQ } else { CC_NE };
                                if fuse {
                                    Some(cc)
                                } else {
                                    let rd = value(dst).reg(X3);
                                    asm.cset(rd, cc);
                                    asm.store(rd, value(dst));
                                    None
                                }
                            } else if lhs_ty == IrType::Float {
                                asm.float_binary(op, value(dst), value(lhs), value(rhs), fuse)?
                            } else {
                                let nn = non_neg.get(lhs.0 as usize).copied().unwrap_or(false);
                                asm.binary(op, value(dst), value(lhs), value(rhs), fuse, nn)
                            };
                        }
                    }
                    IrInst::UnaryOp { dst, op, src } => {
                        if consts.contains_key(&dst) {
                            continue;
                        }
                        if op == IrUnaryOp::Neg
                            && f.vreg_types[src.0 as usize] == IrType::Float
                            && matches!(
                                (value(src), value(dst)),
                                (Home::FReg(_), _) | (_, Home::FReg(_))
                            )
                        {
                            let dn = asm.finput(value(src), 0);
                            let dd = value(dst).freg(0);
                            asm.emit(0x1E61_4000 | (dn << 5) | dd); // FNEG Dd, Dn
                            asm.fstore(dd, value(dst));
                            continue;
                        }
                        asm.load(X8, value(src));
                        match op {
                            IrUnaryOp::Neg if f.vreg_types[src.0 as usize] == IrType::Float => {
                                asm.emit(0xD241_0108)
                            } // EOR X8,X8,#1<<63
                            IrUnaryOp::Neg => asm.sub_rr(X8, XZR, X8),
                            IrUnaryOp::Not => {
                                asm.cmp_imm(X8, 0);
                                asm.cset(X8, CC_EQ);
                            }
                        }
                        asm.store(X8, value(dst));
                    }
                    IrInst::Clamp {
                        dst,
                        val,
                        low,
                        high,
                    } => {
                        asm.load(X8, value(val));
                        asm.load(X16, value(low));
                        asm.load(X17, value(high));
                        asm.cmp_rr(X8, X16);
                        asm.csel(X8, X16, X8, CC_LT);
                        asm.cmp_rr(X8, X17);
                        asm.csel(X8, X17, X8, CC_GT);
                        asm.store(X8, value(dst));
                    }
                    IrInst::PercentRound {
                        dst,
                        val,
                        rate,
                        subtract,
                    } => {
                        asm.load(X0, value(val));
                        asm.load(X1, value(rate));
                        asm.mov_imm64(X2, if subtract { u64::MAX } else { 1 });
                        asm.bl(rt.percent);
                        asm.store(X0, value(dst));
                    }
                    IrInst::AssertNonZero { val, .. } => {
                        if matches!(value(val),Home::Constant(c) if c!=0) {
                            continue;
                        }
                        asm.load(X8, value(val));
                        let ok = asm.label();
                        asm.cbnz(X8, ok);
                        asm.brk(2);
                        asm.bind(ok);
                    }
                    IrInst::AssertInBounds { list, idx, .. } => {
                        asm.load(X8, value(idx));
                        asm.load(X16, value(list));
                        asm.ldr(X16, X16, 0); // len
                        asm.cmp_rr(X8, X16);
                        let ok = asm.label();
                        asm.b_cond(CC_CC, ok); // unsigned idx < len
                        asm.brk(3);
                        asm.bind(ok);
                    }
                    IrInst::IntToStr { dst, val } => {
                        asm.load(X0, value(val));
                        asm.bl(rt.int_to_str);
                        asm.store(X0, value(dst));
                    }
                    IrInst::BoolToStr { dst, val } => {
                        asm.load(X8, value(val));
                        asm.mov_rodata_addr(X16, true_off);
                        asm.mov_rodata_addr(X17, false_off);
                        asm.cmp_imm(X8, 0);
                        asm.csel(X8, X16, X17, CC_NE);
                        asm.store(X8, value(dst));
                    }
                    IrInst::StrConcat { dst, lhs, rhs } => {
                        asm.load(X0, value(lhs));
                        asm.load(X1, value(rhs));
                        asm.bl(rt.str_concat);
                        asm.store(X0, value(dst));
                    }
                    IrInst::StrContains {
                        dst,
                        haystack,
                        needle,
                    } => {
                        asm.load(X0, value(haystack));
                        asm.load(X1, value(needle));
                        asm.bl(rt.str_contains);
                        asm.store(X0, value(dst));
                    }
                    IrInst::Print { val } => {
                        asm.load(X0, value(val));
                        asm.bl(rt.print);
                    }
                    IrInst::FileRead { dst, path } => {
                        asm.load(X0, value(path));
                        asm.bl(rt.file_read);
                        asm.store(X0, value(dst));
                    }
                    IrInst::FileWrite { path, content } => {
                        asm.load(X0, value(path));
                        asm.load(X1, value(content));
                        asm.bl(rt.file_write);
                    }
                    IrInst::ClockMs { dst } => {
                        asm.bl(rt.clock_ms);
                        asm.store(X0, value(dst));
                    }
                    IrInst::TcpServeHttpOnce { dst, port, body } => {
                        asm.load(X0, value(port));
                        asm.load(X1, value(body));
                        asm.bl(rt.serve_http);
                        asm.store(X0, value(dst));
                    }
                    IrInst::AllocRecord { dst, ref fields } => {
                        let size = (fields.len() * 8).max(8) as u64;
                        if reclaim && size < 4096 {
                            let slow = asm.label();
                            let alloc_done = asm.label();
                            asm.cbz(X27, slow);
                            asm.add_imm(X16, X27, size as u32);
                            asm.cmp_rr(X16, X28);
                            asm.b_cond(CC_HI, slow);
                            asm.mov_rr(X0, X27);
                            asm.mov_rr(X27, X16);
                            asm.b(alloc_done);
                            asm.bind(slow);
                            asm.mov_imm64(X0, size);
                            asm.bl(rt.alloc);
                            asm.bind(alloc_done);
                        } else {
                            asm.mov_imm64(X0, size);
                            asm.bl(rt.alloc);
                        }
                        asm.store(X0, value(dst));
                        for (i, &fv) in fields.iter().enumerate() {
                            asm.load(X8, value(fv));
                            asm.str(X8, X0, (i * 8) as u32);
                        }
                    }
                    IrInst::LoadField {
                        dst,
                        ptr,
                        field_idx,
                    } => {
                        asm.load(X8, value(ptr));
                        asm.ldr(X8, X8, field_idx * 8);
                        asm.store(X8, value(dst));
                    }
                    IrInst::ListNew { dst, ref elems } => {
                        if resets[blk_idx].member {
                            // A nonescaping list cannot grow in this region. Give
                            // it an inline header for the list sum cache check.
                            asm.mov_imm64(X0, 32 + 8 * elems.len() as u64);
                            asm.bl(rt.alloc);
                            asm.mov_imm64(X1, 1);
                            asm.str(X1, X0, 0);
                            asm.add_imm(X0, X0, 8);
                            asm.mov_imm64(X1, elems.len() as u64);
                            asm.str(X1, X0, 0);
                            asm.str(X1, X0, 8);
                            asm.add_imm(X1, X0, 24);
                            asm.str(X1, X0, 16);
                        } else {
                            asm.mov_imm64(X0, elems.len() as u64);
                            asm.bl(rt.list_new);
                        }
                        asm.store(X0, value(dst));
                        if !elems.is_empty() {
                            asm.ldr(X16, X0, 16);
                            for (chunk, values) in elems.chunks(4096).enumerate() {
                                if chunk != 0 {
                                    asm.add_imm_lsl12(X16, X16, 8);
                                }
                                for (i, &ev) in values.iter().enumerate() {
                                    asm.load(X8, value(ev));
                                    asm.str(X8, X16, (i * 8) as u32);
                                }
                            }
                        }
                    }
                    IrInst::ListLen { dst, list } => {
                        asm.load(X8, value(list));
                        asm.ldr(X8, X8, 0);
                        asm.store(X8, value(dst));
                    }
                    IrInst::ListAppend { list, val } => {
                        asm.load(X0, value(list));
                        asm.load(X1, value(val));
                        let grow = asm.label();
                        let done = asm.label();
                        asm.ldr(X2, X0, 0);
                        asm.ldr(X3, X0, 8);
                        asm.cmp_rr(X2, X3);
                        asm.b_cond(CC_CS, grow);
                        append_stubs.push((grow, done));
                        asm.ldr(X3, X0, 16);
                        asm.emit(0x8B02_0C63); // ADD X3,X3,X2,LSL #3
                        asm.str(X1, X3, 0);
                        asm.add_imm(X2, X2, 1);
                        asm.str(X2, X0, 0);
                        asm.bind(done);
                    }
                    IrInst::ListGetOrDefault {
                        dst,
                        list,
                        idx,
                        default,
                    } => {
                        let base = asm.input(value(list), X0);
                        let index = asm.input(value(idx), X1);
                        let done = asm.label();
                        let rd = value(dst).reg(X3);
                        let out = if rd == base || rd == index { X3 } else { rd };
                        asm.load(out, value(default));
                        asm.ldr(X2, base, 0);
                        asm.cmp_rr(index, X2);
                        asm.b_cond(CC_CS, done);
                        asm.ldr(X2, base, 16);
                        asm.emit(0xF860_7840 | (index << 16) | out); // LDR out,[X2,index,LSL #3]
                        asm.bind(done);
                        asm.store(out, value(dst));
                    }
                    IrInst::ListTake { dst, list, count } => {
                        asm.load(X0, value(list));
                        asm.load(X1, value(count));
                        asm.bl(rt.list_take);
                        asm.store(X0, value(dst));
                    }
                    IrInst::AllocCap { dst, ref methods } => {
                        let vtable_size = (methods.len() * 16).max(16) as u64;
                        asm.mov_imm64(X0, vtable_size);
                        asm.bl(rt.alloc);
                        asm.store(X0, value(dst));
                        for (i, (func_id, env)) in methods.iter().enumerate() {
                            let env_size = (env.len() * 8).max(8) as u64;
                            asm.mov_imm64(X0, env_size);
                            asm.bl(rt.alloc);
                            // Fill env record (X0 = env ptr)
                            for (j, &ev) in env.iter().enumerate() {
                                asm.load(X8, value(ev));
                                asm.str(X8, X0, (j * 8) as u32);
                            }
                            asm.load(X16, value(dst));
                            asm.mov_func_addr(X17, *func_id);
                            asm.str(X17, X16, (i * 16) as u32);
                            asm.str(X0, X16, (i * 16 + 8) as u32);
                        }
                    }
                    IrInst::Call {
                        dst,
                        func,
                        ref args,
                    } => {
                        if last
                            && func == f.id
                            && matches!(blk.term, IrTerminator::Return(v) if v == dst)
                        {
                            // Stage every argument outside its home before reassigning parameters.
                            for (k, &v) in args.iter().enumerate() {
                                if k < 8 {
                                    asm.load(k as u32, value(v));
                                } else {
                                    asm.load(X8, value(v));
                                    asm.str(X8, FP, 16 + (k as u32 - 8) * 8);
                                }
                            }
                            if reclaim {
                                asm.load_sp_slot(X27, saved_arena_off);
                            }
                            asm.b(body);
                            continue 'blocks;
                        }
                        let stack_args = args.len().saturating_sub(8);
                        let stack_bytes = ((stack_args * 8) as u32).next_multiple_of(16);
                        if stack_bytes > 0 {
                            asm.sub_sp(stack_bytes);
                            for (k, &av) in args[8..].iter().enumerate() {
                                asm.load(X8, value(av).offset(stack_bytes));
                                asm.str(X8, SP, (k * 8) as u32);
                            }
                        }
                        for (k, &av) in args.iter().take(8).enumerate() {
                            asm.load(k as u32, value(av).offset(stack_bytes));
                        }
                        let target_lbl = if func == f.id {
                            recursive_lookup.unwrap_or(f_lbl)
                        } else {
                            *asm.func_labels.get(&func).ok_or("unknown call target")?
                        };
                        asm.bl(target_lbl);
                        if stack_bytes > 0 {
                            asm.add_sp(stack_bytes);
                        }
                        if let Some(d) = dst {
                            asm.store(X0, value(d));
                        }
                    }
                    IrInst::CallCap {
                        dst,
                        cap,
                        method_idx,
                        ref args,
                    } => {
                        // First arg X0 is env ptr; user args follow starting at index 1.
                        let total_args = 1 + args.len();
                        let stack_args = total_args.saturating_sub(8);
                        let stack_bytes = ((stack_args * 8) as u32).next_multiple_of(16);
                        if stack_bytes > 0 {
                            asm.sub_sp(stack_bytes);
                            for (k, &av) in args[7..].iter().enumerate() {
                                asm.load(X8, value(av).offset(stack_bytes));
                                asm.str(X8, SP, (k * 8) as u32);
                            }
                        }
                        for (k, &av) in args.iter().take(7).enumerate() {
                            asm.load((k + 1) as u32, value(av).offset(stack_bytes));
                        }
                        asm.load(X16, value(cap).offset(stack_bytes));
                        asm.ldr(X17, X16, method_idx * 16); // fn ptr
                        asm.ldr(X0, X16, method_idx * 16 + 8); // env ptr
                        asm.blr(X17);
                        if stack_bytes > 0 {
                            asm.add_sp(stack_bytes);
                        }
                        if let Some(d) = dst {
                            asm.store(X0, value(d));
                        }
                    }
                    IrInst::CCall {
                        dst,
                        ref library,
                        ref symbol,
                        ref arg_types,
                        ret_type,
                        ref c_arg_types,
                        ref c_ret_type,
                        variadic_fixed,
                        ref args,
                    } => {
                        let signature = CSignature {
                            params: resolve_c_arg_types(arg_types, c_arg_types),
                            ret: resolve_c_ret_type(ret_type, c_ret_type.as_ref()),
                            variadic_fixed,
                        };
                        if signature.params.len() != args.len() {
                            return Err(format!("C call `{symbol}` has mismatched argument types"));
                        }
                        let homes: Vec<Home> = args.iter().map(|&v| value(v)).collect();
                        let staged = asm.stage_args(&homes);
                        asm.c_call(&rt, os, library, symbol, &signature, h.c_callbacks);
                        asm.add_sp(staged);
                        if let Some(d) = dst {
                            asm.store(X0, value(d));
                        }
                    }
                    IrInst::CCallbackPtr {
                        dst,
                        func,
                        ref param_types,
                        ref ret_type,
                    } => {
                        let signature = CSignature {
                            params: param_types.clone(),
                            ret: ret_type.clone(),
                            variadic_fixed: None,
                        };
                        let trampoline = asm.intern_c_callback(func, signature);
                        asm.mov_label_addr(X8, trampoline);
                        asm.store(X8, value(dst));
                    }
                    IrInst::HostStdCall {
                        dst,
                        ref module,
                        ref func,
                        ref arg_kinds,
                        ret_kind,
                        ref args,
                    } => {
                        if arg_kinds.len() != args.len() || args.len() > u8::MAX.into() {
                            return Err(format!("invalid arguments for `{module}.{func}`"));
                        }
                        let homes: Vec<Home> = args.iter().map(|&v| value(v)).collect();
                        let staged = asm.stage_args(&homes);
                        let desc = push_host_desc(&mut rodata, module, func, ret_kind, arg_kinds);
                        asm.mov_rodata_addr(X0, desc);
                        asm.mov_rr(X1, SP);
                        asm.bl(rt.host_call);
                        asm.add_sp(staged);
                        if let Some(d) = dst {
                            asm.store(X0, value(d));
                        }
                    }
                    IrInst::Select {
                        dst,
                        cond,
                        then_val,
                        else_val,
                    } => {
                        let cc = fused.take().unwrap_or_else(|| {
                            let r = asm.input(value(cond), X8);
                            asm.cmp_imm(r, 0);
                            CC_NE
                        });
                        if f.vreg_types[dst.0 as usize] == IrType::Float {
                            let dt = asm.finput(value(then_val), 0);
                            let de = asm.finput(value(else_val), 1);
                            let dd = value(dst).freg(0);
                            asm.fcsel(dd, dt, de, cc);
                            asm.fstore(dd, value(dst));
                        } else {
                            let yes = asm.input(value(then_val), X16);
                            let no = asm.input(value(else_val), X17);
                            let rd = value(dst).reg(X8);
                            asm.csel(rd, yes, no, cc);
                            asm.store(rd, value(dst));
                        }
                    }
                    IrInst::FloatToStr { dst, val } => {
                        asm.load(X0, value(val));
                        asm.bl(rt.float_to_str);
                        asm.store(X0, value(dst));
                    }
                    IrInst::ListSum {
                        dst,
                        list,
                        is_float,
                        associative,
                    } => {
                        asm.load(X0, value(list));
                        asm.bl(rt.list_sum[super::x86_64::reduction_mode(is_float, associative)]);
                        asm.store(X0, value(dst));
                    }
                    IrInst::ListGet { dst, list, idx } => {
                        asm.load(X0, value(list));
                        asm.load(X1, value(idx));
                        asm.ldr(X2, X0, 16);
                        asm.emit(0xF861_7840);
                        asm.store(X0, value(dst));
                    }
                    IrInst::ListSet { list, idx, val } => {
                        asm.load(X0, value(list));
                        asm.load(X1, value(idx));
                        asm.load(X3, value(val));
                        let inline = asm.label();
                        asm.sub_imm(X2, X0, 8);
                        asm.ldr(X2, X2, 0);
                        asm.cbnz(X2, inline);
                        asm.str(XZR, X0, 24);
                        asm.str(XZR, X0, 32);
                        asm.bind(inline);
                        asm.ldr(X2, X0, 16);
                        asm.emit(0xF821_7843);
                    }
                    IrInst::ListDot {
                        dst,
                        lhs,
                        rhs,
                        len,
                        is_float,
                        associative,
                    } => {
                        asm.load(X0, value(lhs));
                        asm.load(X1, value(rhs));
                        asm.load(X2, value(len));
                        asm.dot(is_float, associative);
                        asm.store(X0, value(dst));
                    }
                    IrInst::ListWeightedSum {
                        dst,
                        ref terms,
                        len,
                    } => {
                        asm.load(X6, value(len));
                        asm.mov_imm64(X7, 0);
                        for &(list, _) in terms {
                            asm.load(X0, value(list));
                            asm.ldr(X1, X0, 0);
                            asm.cmp_rr(X1, X6);
                            asm.csel(X6, X1, X6, CC_LT);
                        }
                        let done = asm.label();
                        asm.cmp_imm(X6, 0);
                        asm.b_cond(CC_LE, done);
                        for &(list, w) in terms {
                            asm.load(X0, value(list));
                            asm.ldr(X2, X0, 16);
                            asm.mov_rr(X1, X6);
                            asm.mov_imm64(X4, 1);
                            asm.bl(rt.prefix);
                            asm.mov_imm64(X1, w as u64);
                            asm.emit(0x9B01_1C07);
                        }
                        asm.bind(done);
                        asm.store(X7, value(dst));
                    }
                    IrInst::MatMulSum {
                        dst,
                        a,
                        b,
                        rows,
                        inner,
                        cols,
                    } => {
                        for (i, v) in [a, b, rows, inner, cols].into_iter().enumerate() {
                            asm.load(i as u32, value(v));
                        }
                        asm.matrix();
                        asm.store(X0, value(dst));
                    }
                    IrInst::SimdFloatBatch {
                        dst,
                        chains,
                        steps,
                        ref inputs,
                        ref init_ops,
                        ref body_ops,
                        result_reg,
                        ..
                    } => {
                        asm.load(X0, value(chains));
                        asm.load(X1, value(steps));
                        for (i, &v) in inputs.iter().enumerate() {
                            asm.load(X2, value(v));
                            asm.emit(0x4e08_0c00 | (X2 << 5) | (16 + i as u32));
                        }
                        asm.chains(inputs.len() as u32, init_ops, body_ops, result_reg.into());
                        asm.store(X0, value(dst));
                    }
                    IrInst::CoupledModSum {
                        dst,
                        steps,
                        modulus,
                        ref lanes,
                    } => {
                        asm.load(X16, value(steps));
                        for (i, lane) in lanes.iter().enumerate() {
                            asm.load(i as u32, value(lane.init));
                        }
                        asm.coupled(modulus, lanes, rt.product, &mut rodata);
                        asm.store(X0, value(dst));
                    }
                    IrInst::MapLen { map, dst } => {
                        asm.load(X0, value(map));
                        asm.ldr(X0, X0, 0);
                        asm.store(X0, value(dst));
                    }
                    IrInst::MapNew { key_is_str, dst } => {
                        asm.mov_imm64(X3, 0);
                        asm.bl(rt.maps[key_is_str as usize]);
                        asm.store(X0, value(dst));
                    }
                    IrInst::MapSet {
                        map,
                        key,
                        key_is_str,
                        ..
                    }
                    | IrInst::MapGetOrDefault {
                        map,
                        key,
                        key_is_str,
                        ..
                    }
                    | IrInst::MapHas {
                        map,
                        key,
                        key_is_str,
                        ..
                    }
                    | IrInst::MapRemove {
                        map,
                        key,
                        key_is_str,
                    } => {
                        asm.load(X0, value(map));
                        asm.load(X1, value(key));
                        let op = match *inst {
                            IrInst::MapSet { val, .. } => {
                                asm.load(X2, value(val));
                                1
                            }
                            IrInst::MapGetOrDefault { default, .. } => {
                                asm.load(X2, value(default));
                                2
                            }
                            IrInst::MapHas { .. } => 3,
                            _ => 4,
                        };
                        asm.mov_imm64(X3, op);
                        asm.bl(rt.maps[key_is_str as usize]);
                        if let Some(dst) = inst.dst() {
                            asm.store(X0, value(dst));
                        }
                    }
                    IrInst::ModLinearSum {
                        dst,
                        init,
                        mul,
                        add,
                        modulus,
                        steps,
                    } => {
                        asm.load(X0, value(init)); // s
                        asm.load(X1, value(steps)); // n
                        asm.mod_sum(super::x86_64::Recurrence { mul, add, modulus });
                        asm.store(X5, value(dst));
                    }
                    IrInst::CMemRead { dst, ptr, width } => {
                        asm.load(X0, value(ptr));
                        match width {
                            CMemWidth::I64 | CMemWidth::F64 => asm.ldr(X0, X0, 0),
                            CMemWidth::U8 => asm.ldrb(X0, X0, 0),
                        }
                        asm.store(X0, value(dst));
                    }
                    IrInst::CMemWrite { ptr, val, width } => {
                        asm.load(X0, value(ptr));
                        asm.load(X1, value(val));
                        match width {
                            CMemWidth::I64 | CMemWidth::F64 => asm.str(X1, X0, 0),
                            CMemWidth::U8 => asm.strb(X1, X0, 0),
                        }
                    }
                    IrInst::CReadCStr { dst, ptr } => {
                        asm.load(X0, value(ptr));
                        asm.bl(rt.cstr_to_str);
                        asm.store(X0, value(dst));
                    }
                    IrInst::Nop => {}
                }
            }

            if resets[blk_idx].restore {
                asm.load_sp_slot(X27, watermark);
            }
            match blk.term {
                IrTerminator::Jump(next) => {
                    if Some(next) != next_block {
                        asm.b(block_labels[&next]);
                    }
                }
                IrTerminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    let invert = Some(then_bb) == next_block;
                    let (taken, other) = if invert {
                        (else_bb, then_bb)
                    } else {
                        (then_bb, else_bb)
                    };
                    if let Some(yes) = resets[blk_idx].restore_if {
                        let cc = fused.unwrap_or_else(|| {
                            let r = asm.input(value(cond), X8);
                            asm.cmp_imm(r, 0);
                            CC_NE
                        });
                        asm.load_sp_slot(X16, watermark);
                        asm.csel(X27, X16, X27, cc ^ u32::from(!yes));
                        fused = Some(cc);
                    }
                    let target = block_labels[&taken];
                    if let Some(cc) = fused {
                        asm.b_cond(cc ^ u32::from(invert), target);
                    } else {
                        let r = asm.input(value(cond), X8);
                        if invert {
                            asm.cbz(r, target)
                        } else {
                            asm.cbnz(r, target)
                        }
                    }
                    if Some(other) != next_block {
                        asm.b(block_labels[&other]);
                    }
                }
                IrTerminator::Return(val) => {
                    if let Some(v) = val {
                        asm.load(X0, value(v));
                    }
                    if reclaim {
                        asm.load_sp_slot(X27, saved_arena_off);
                    }
                    for (i, &d) in layout.saved_fp.iter().enumerate() {
                        asm.load_sp_fslot(d, saved_fp_off + i as u32 * 8);
                    }
                    for (i, &r) in layout.saved.iter().enumerate() {
                        asm.load_sp_slot(r, layout.bytes + i as u32 * 8);
                    }
                    if frame_size > 0 {
                        asm.add_sp(frame_size);
                    }
                    asm.ldp_post(FP, LR, SP, 16);
                    asm.ret();
                }
                IrTerminator::Trap(_) => {
                    asm.brk(4);
                }
            }
        }
        for (grow, done) in append_stubs {
            asm.bind(grow);
            asm.bl(rt.list_append);
            asm.b(done);
        }
    }

    for callback in std::mem::take(&mut asm.c_callbacks) {
        asm.emit_c_callback(&rt, os, &callback)?;
    }

    let c_imports = std::mem::take(&mut asm.c_imports);
    let got_fixups = std::mem::take(&mut asm.got_fixups);
    let cb_state_fixups = std::mem::take(&mut asm.cb_state_fixups);
    let (code, code_fixups, rodata_fixups) = asm.resolve()?;
    let stats = Aarch64CodegenStats {
        functions: h.functions.len(),
        instructions: ir_inst_count,
        bytes: code.len(),
    };
    Ok(CompiledAarch64 {
        os,
        code,
        rodata,
        entry_offset,
        code_fixups,
        rodata_fixups,
        c_imports,
        got_fixups,
        cb_state_fixups,
        stats,
    })
}

fn patch_adrp(code: &mut [u8], at: usize, code_vaddr: u64, target: u64) -> u32 {
    let pc_page = (code_vaddr + at as u64) & !0xFFF;
    let delta_pages = (((target & !0xFFF) as i64) - (pc_page as i64)) >> 12;
    let immlo = (delta_pages as u32) & 0x3;
    let immhi = ((delta_pages as u32) >> 2) & 0x7_FFFF;
    let rd = u32::from_le_bytes(code[at..at + 4].try_into().unwrap()) & 0x1F;
    let adrp = 0x9000_0000 | (immlo << 29) | (immhi << 5) | rd;
    code[at..at + 4].copy_from_slice(&adrp.to_le_bytes());
    rd
}

fn patch_adrp_add_fixups(
    code: &mut [u8],
    fixups: &[Aarch64Fixup],
    code_vaddr: u64,
    target_base_vaddr: u64,
) {
    for fx in fixups {
        let target = target_base_vaddr + fx.target_offset as u64;
        let off = fx.code_offset;
        let rd = patch_adrp(code, off, code_vaddr, target);
        let add = 0x9100_0000 | (((target as u32) & 0xFFF) << 10) | (rd << 5) | rd;
        code[off + 4..off + 8].copy_from_slice(&add.to_le_bytes());
    }
}

fn patch_got_fixups(code: &mut [u8], fixups: &[Aarch64Fixup], code_vaddr: u64, got_vaddr: u64) {
    for fx in fixups {
        let target = got_vaddr + fx.target_offset as u64;
        let off = fx.code_offset;
        let rd = patch_adrp(code, off, code_vaddr, target);
        let ldr = 0xF940_0000 | ((((target as u32) & 0xFFF) / 8) << 10) | (rd << 5) | rd;
        code[off + 4..off + 8].copy_from_slice(&ldr.to_le_bytes());
    }
}

// ============================================================================
// Linux AArch64 ELF64 Executable Emitter (compatible with elf::read_embedded_proof_certificate)
// ============================================================================

const ELF_BASE: u64 = 0x40_0000;
const ELF_PAGE: usize = 0x1000;
const EM_AARCH64: u16 = 183;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_NOTE: u32 = 4;
const PT_PHDR: u32 = 6;
const R_AARCH64_GLOB_DAT: u64 = 1025;
const ELF_DYNAMIC_PAGE: usize = 0x1_0000; // largest ARM64 kernel page size
const ELF_INTERP: &[u8] = b"/lib/ld-linux-aarch64.so.1\0";
const CLARITY_NOTE_TYPE: u32 = 0x434C_5046;
const CLARITY_NOTE_NAME: &[u8] = b"CLARITY\0";

fn push_u16(buf: &mut Vec<u8>, v: u16) {
    buf.extend_from_slice(&v.to_le_bytes());
}
fn push_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}
fn push_u64(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn align_up(v: usize, align: usize) -> usize {
    v.next_multiple_of(align)
}

fn build_elf_proof_note(proof: &[u8]) -> Vec<u8> {
    let mut note = Vec::new();
    push_u32(&mut note, CLARITY_NOTE_NAME.len() as u32);
    push_u32(&mut note, proof.len() as u32);
    push_u32(&mut note, CLARITY_NOTE_TYPE);
    note.extend_from_slice(CLARITY_NOTE_NAME);
    while !note.len().is_multiple_of(4) {
        note.push(0);
    }
    note.extend_from_slice(proof);
    while !note.len().is_multiple_of(4) {
        note.push(0);
    }
    note
}

// Same layout as `elf::emit_elf64_dynamic`: file offsets map directly to addresses.
fn emit_elf64_aarch64_dynamic(compiled: &CompiledAarch64, proof_cert: Option<&[u8]>) -> Vec<u8> {
    let imports = &compiled.c_imports;
    let mut dynstr = vec![0u8];
    let mut intern = |s: &str| {
        let off = dynstr.len();
        dynstr.extend_from_slice(s.as_bytes());
        dynstr.push(0);
        off as u32
    };
    let mut libraries = BTreeMap::new();
    let mut needed = Vec::new();
    for import in imports {
        libraries.entry(import.library.as_str()).or_insert_with(|| {
            needed.push(intern(&import.library));
        });
    }
    let symbols: Vec<u32> = imports.iter().map(|i| intern(&i.symbol)).collect();

    let note = proof_cert.map(build_elf_proof_note).unwrap_or_default();
    let phnum = 5 + usize::from(proof_cert.is_some());
    let interp_off = 64 + 56 * phnum;
    let dynstr_off = interp_off + ELF_INTERP.len();
    let dynsym_off = align_up(dynstr_off + dynstr.len(), 8);
    let hash_off = dynsym_off + (1 + imports.len()) * 24;
    let rela_off = align_up(hash_off + (4 + imports.len()) * 4, 8);
    let rela_len = imports.len() * 24;
    let code_off = align_up(rela_off + rela_len, 16);
    let rodata_off = align_up(code_off + compiled.code.len(), 8);
    let note_off = align_up(rodata_off + compiled.rodata.len(), 4);
    let rx_end = note_off + note.len();
    let dynamic_off = align_up(rx_end, ELF_DYNAMIC_PAGE);
    let dynamic_len = (needed.len() + 10) * 16;
    let got_off = dynamic_off + dynamic_len;
    let cb_state_off = got_off + imports.len() * 8;
    let end = cb_state_off + compiled.cb_state_bytes();
    let vaddr = |off: usize| ELF_BASE + off as u64;

    let mut code = compiled.code.clone();
    let code_vaddr = vaddr(code_off);
    patch_adrp_add_fixups(&mut code, &compiled.code_fixups, code_vaddr, code_vaddr);
    patch_adrp_add_fixups(
        &mut code,
        &compiled.rodata_fixups,
        code_vaddr,
        vaddr(rodata_off),
    );
    patch_got_fixups(&mut code, &compiled.got_fixups, code_vaddr, vaddr(got_off));
    patch_adrp_add_fixups(
        &mut code,
        &compiled.cb_state_fixups,
        code_vaddr,
        vaddr(cb_state_off),
    );

    let mut out = b"\x7fELF\x02\x01\x01".to_vec();
    out.resize(16, 0);
    push_u16(&mut out, 2); // ET_EXEC
    push_u16(&mut out, EM_AARCH64);
    push_u32(&mut out, 1); // EV_CURRENT
    push_u64(&mut out, vaddr(code_off + compiled.entry_offset));
    push_u64(&mut out, 64); // e_phoff
    push_u64(&mut out, 0); // e_shoff
    push_u32(&mut out, 0); // e_flags
    for field in [64, 56, phnum as u16, 64, 0, 0] {
        push_u16(&mut out, field);
    }
    let mut segment = |kind: u32, flags: u32, start: usize, end: usize, align: usize| {
        push_u32(&mut out, kind);
        push_u32(&mut out, flags);
        push_u64(&mut out, start as u64);
        push_u64(&mut out, vaddr(start));
        push_u64(&mut out, vaddr(start));
        push_u64(&mut out, (end - start) as u64);
        push_u64(&mut out, (end - start) as u64);
        push_u64(&mut out, align as u64);
    };
    segment(PT_PHDR, 4, 64, interp_off, 8);
    segment(PT_INTERP, 4, interp_off, dynstr_off, 1);
    segment(PT_LOAD, 5, 0, rx_end, ELF_DYNAMIC_PAGE);
    segment(PT_LOAD, 6, dynamic_off, end, ELF_DYNAMIC_PAGE);
    segment(PT_DYNAMIC, 6, dynamic_off, got_off, 8);
    if proof_cert.is_some() {
        segment(PT_NOTE, 4, note_off, rx_end, 4);
    }

    out.extend_from_slice(ELF_INTERP);
    out.extend_from_slice(&dynstr);
    out.resize(dynsym_off + 24, 0); // STN_UNDEF
    for &name in &symbols {
        push_u32(&mut out, name);
        out.extend_from_slice(&[0x12, 0]); // STB_GLOBAL | STT_FUNC, STV_DEFAULT
        push_u16(&mut out, 0); // SHN_UNDEF
        push_u64(&mut out, 0);
        push_u64(&mut out, 0);
    }
    // SysV hash table with one empty bucket: nothing is exported.
    push_u32(&mut out, 1);
    push_u32(&mut out, 1 + imports.len() as u32);
    out.resize(rela_off, 0);
    for i in 0..imports.len() {
        push_u64(&mut out, vaddr(got_off + i * 8));
        push_u64(&mut out, ((i as u64 + 1) << 32) | R_AARCH64_GLOB_DAT);
        push_u64(&mut out, 0);
    }
    out.resize(code_off, 0);
    out.extend_from_slice(&code);
    out.resize(rodata_off, 0);
    out.extend_from_slice(&compiled.rodata);
    out.resize(note_off, 0);
    out.extend_from_slice(&note);
    out.resize(dynamic_off, 0);
    let entries = needed.iter().map(|&n| (1, u64::from(n))).chain([
        (4, vaddr(hash_off)),      // DT_HASH
        (5, vaddr(dynstr_off)),    // DT_STRTAB
        (6, vaddr(dynsym_off)),    // DT_SYMTAB
        (7, vaddr(rela_off)),      // DT_RELA
        (8, rela_len as u64),      // DT_RELASZ
        (9, 24),                   // DT_RELAENT
        (10, dynstr.len() as u64), // DT_STRSZ
        (11, 24),                  // DT_SYMENT
        (30, 8),                   // DT_FLAGS = DF_BIND_NOW
        (0, 0),                    // DT_NULL
    ]);
    for (tag, value) in entries {
        push_u64(&mut out, tag);
        push_u64(&mut out, value);
    }
    debug_assert_eq!(out.len(), got_off);
    out.resize(end, 0);
    out
}

pub fn emit_elf64_aarch64(compiled: &CompiledAarch64, proof_cert: Option<&[u8]>) -> Vec<u8> {
    if compiled.needs_data_segment() {
        return emit_elf64_aarch64_dynamic(compiled, proof_cert);
    }
    let note_bytes = proof_cert.map(build_elf_proof_note);
    let phnum: u16 = 1 + u16::from(note_bytes.is_some());
    let code_file_off = align_up(64 + 56 * phnum as usize, 16);
    let code_vaddr = ELF_BASE + code_file_off as u64;
    let code_len = compiled.code.len().max(4);

    let rodata_file_off = align_up(code_file_off + code_len, 8);
    let rodata_vaddr = ELF_BASE + rodata_file_off as u64;
    let rodata_len = compiled.rodata.len();

    let note_file_off = rodata_file_off + align_up(rodata_len, 4);
    let note_vaddr = ELF_BASE + note_file_off as u64;

    let mut code = compiled.code.clone();
    patch_adrp_add_fixups(&mut code, &compiled.code_fixups, code_vaddr, code_vaddr);
    patch_adrp_add_fixups(&mut code, &compiled.rodata_fixups, code_vaddr, rodata_vaddr);

    let mut out = Vec::new();
    // ELF64 header (64 bytes)
    out.extend_from_slice(b"\x7fELF");
    out.push(2); // ELFCLASS64
    out.push(1); // ELFDATA2LSB
    out.push(1); // EV_CURRENT
    out.push(0); // ELFOSABI_NONE
    out.extend_from_slice(&[0u8; 8]);
    push_u16(&mut out, 2); // ET_EXEC
    push_u16(&mut out, EM_AARCH64);
    push_u32(&mut out, 1); // EV_CURRENT
    push_u64(&mut out, code_vaddr + compiled.entry_offset as u64); // e_entry
    push_u64(&mut out, 64); // e_phoff
    push_u64(&mut out, 0); // e_shoff
    push_u32(&mut out, 0); // e_flags
    push_u16(&mut out, 64); // e_ehsize
    push_u16(&mut out, 56); // e_phentsize
    push_u16(&mut out, phnum);
    push_u16(&mut out, 64); // e_shentsize
    push_u16(&mut out, 0); // e_shnum
    push_u16(&mut out, 0); // e_shstrndx

    // Program header 0: PT_LOAD RX (headers + code)
    push_u32(&mut out, PT_LOAD);
    push_u32(&mut out, 5); // PF_R | PF_X
    push_u64(&mut out, 0);
    push_u64(&mut out, ELF_BASE);
    push_u64(&mut out, ELF_BASE);
    let image_size = note_bytes
        .as_ref()
        .map_or(rodata_file_off + rodata_len, |n| note_file_off + n.len());
    push_u64(&mut out, image_size as u64);
    push_u64(&mut out, image_size as u64);
    push_u64(&mut out, ELF_PAGE as u64);

    if let Some(ref note) = note_bytes {
        push_u32(&mut out, PT_NOTE);
        push_u32(&mut out, 4); // PF_R
        push_u64(&mut out, note_file_off as u64);
        push_u64(&mut out, note_vaddr);
        push_u64(&mut out, note_vaddr);
        push_u64(&mut out, note.len() as u64);
        push_u64(&mut out, note.len() as u64);
        push_u64(&mut out, 4);
    }

    out.resize(code_file_off, 0);
    out.extend_from_slice(&code);
    out.resize(rodata_file_off, 0);
    out.extend_from_slice(&compiled.rodata);
    if let Some(note) = note_bytes {
        out.resize(note_file_off, 0);
        out.extend_from_slice(&note);
    }
    out
}

// ============================================================================
// macOS Apple Silicon ARM64 Mach-O 64-bit Executable Emitter & Proof Reader
// ============================================================================

const MH_MAGIC_64: u32 = 0xFEED_FACF;
const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const CPU_SUBTYPE_ARM64_ALL: u32 = 0;
const MH_EXECUTE: u32 = 2;
const MH_NOUNDEFS: u32 = 0x1;
const MH_DYLDLINK: u32 = 0x4;
const MH_TWOLEVEL: u32 = 0x80;
const MH_PIE: u32 = 0x0020_0000;
const LC_SYMTAB: u32 = 0x02;
const LC_DYSYMTAB: u32 = 0x0B;
const LC_LOAD_DYLIB: u32 = 0x0C;
const LC_LOAD_DYLINKER: u32 = 0x0E;
const LC_SEGMENT_64: u32 = 0x19;
const LC_CODE_SIGNATURE: u32 = 0x1D;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;
const LC_MAIN: u32 = 0x8000_0028;
const S_NON_LAZY_SYMBOL_POINTERS: u32 = 0x6;
const LIB_SYSTEM: &str = "/usr/lib/libSystem.B.dylib";
const MACHO_PAGE: usize = 0x4000; // 16 KiB Apple Silicon page size
const MACHO_TEXT_VMADDR: u64 = 0x1_0000_0000;

fn push_fixed16(buf: &mut Vec<u8>, s: &[u8]) {
    let mut arr = [0u8; 16];
    let n = s.len().min(16);
    arr[..n].copy_from_slice(&s[..n]);
    buf.extend_from_slice(&arr);
}

// Pure-Rust FIPS 180-4 SHA-256 for ad-hoc Apple Silicon LC_CODE_SIGNATURE page hashes.
fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = Vec::with_capacity(data.len() + 72);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes(chunk[i * 4..i * 4 + 4].try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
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
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn build_adhoc_code_signature(image_prefix: &[u8], text_filesize: u64) -> Vec<u8> {
    let code_limit = image_prefix.len();
    let n_code_slots = code_limit.div_ceil(4096);
    let ident = b"clarity\0";
    let cd_header_len = 88usize;
    let hash_offset = cd_header_len + ident.len();
    let cd_len = hash_offset + n_code_slots * 32;
    let super_len = 20 + cd_len;

    let mut sig = Vec::with_capacity(super_len);
    // CS_SuperBlob (big-endian)
    sig.extend_from_slice(&0xFADE_0CC0u32.to_be_bytes());
    sig.extend_from_slice(&(super_len as u32).to_be_bytes());
    sig.extend_from_slice(&1u32.to_be_bytes()); // count = 1
    sig.extend_from_slice(&0u32.to_be_bytes()); // CSSLOT_CODEDIRECTORY
    sig.extend_from_slice(&20u32.to_be_bytes()); // offset to CodeDirectory

    // CS_CodeDirectory v0x20400 (big-endian)
    sig.extend_from_slice(&0xFADE_0C02u32.to_be_bytes());
    sig.extend_from_slice(&(cd_len as u32).to_be_bytes());
    sig.extend_from_slice(&0x0002_0400u32.to_be_bytes());
    sig.extend_from_slice(&0x0002_0002u32.to_be_bytes()); // CS_ADHOC | CS_LINKER_SIGNED
    sig.extend_from_slice(&(hash_offset as u32).to_be_bytes());
    sig.extend_from_slice(&(cd_header_len as u32).to_be_bytes()); // identOffset
    sig.extend_from_slice(&0u32.to_be_bytes()); // nSpecialSlots
    sig.extend_from_slice(&(n_code_slots as u32).to_be_bytes());
    sig.extend_from_slice(&(code_limit as u32).to_be_bytes());
    sig.push(32); // hashSize = SHA-256
    sig.push(2); // hashType = CS_HASHTYPE_SHA256
    sig.push(0); // platform
    sig.push(12); // pageSize = 2^12 = 4096
    sig.extend_from_slice(&0u32.to_be_bytes()); // spare2
    sig.extend_from_slice(&0u32.to_be_bytes()); // scatterOffset
    sig.extend_from_slice(&0u32.to_be_bytes()); // teamOffset
    sig.extend_from_slice(&0u32.to_be_bytes()); // spare3
    sig.extend_from_slice(&0u64.to_be_bytes()); // codeLimit64
    sig.extend_from_slice(&0u64.to_be_bytes()); // execSegBase (__TEXT fileoff)
    sig.extend_from_slice(&text_filesize.to_be_bytes()); // execSegLimit (__TEXT filesize)
    sig.extend_from_slice(&1u64.to_be_bytes()); // CS_EXECSEG_MAIN_BINARY
    sig.extend_from_slice(ident);

    for page_idx in 0..n_code_slots {
        let start = page_idx * 4096;
        let end = (start + 4096).min(code_limit);
        let digest = sha256(&image_prefix[start..end]);
        sig.extend_from_slice(&digest);
    }
    debug_assert_eq!(sig.len(), super_len);
    sig
}

fn dylib_command_size(path: &str) -> u32 {
    align_up(24 + path.len() + 1, 8) as u32
}

fn push_uleb(buf: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        buf.push(v as u8 | 0x80);
        v >>= 7;
    }
    buf.push(v as u8);
}

struct MachoBinds {
    /// Load order; a library's two-level namespace ordinal is its index plus one.
    dylibs: Vec<String>,
    opcodes: Vec<u8>,
}

impl MachoBinds {
    fn new(imports: &[CImport]) -> Self {
        let mut dylibs = vec![LIB_SYSTEM.to_string()];
        let mut opcodes = Vec::new();
        for (i, import) in imports.iter().enumerate() {
            let path = match import.library.as_str() {
                "libc.so.6" | "libm.so.6" | "libc" | "libm" | "libSystem.B.dylib" => LIB_SYSTEM,
                other => other,
            };
            let index = dylibs.iter().position(|d| d == path).unwrap_or_else(|| {
                dylibs.push(path.to_string());
                dylibs.len() - 1
            });
            let ordinal = index as u64 + 1;
            if ordinal < 16 {
                opcodes.push(0x10 | ordinal as u8); // BIND_OPCODE_SET_DYLIB_ORDINAL_IMM
            } else {
                opcodes.push(0x20); // BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB
                push_uleb(&mut opcodes, ordinal);
            }
            opcodes.push(0x40); // BIND_OPCODE_SET_SYMBOL_TRAILING_FLAGS_IMM
            if !import.symbol.starts_with('_') {
                opcodes.push(b'_');
            }
            opcodes.extend_from_slice(import.symbol.as_bytes());
            opcodes.push(0);
            opcodes.push(0x51); // BIND_OPCODE_SET_TYPE_IMM | BIND_TYPE_POINTER
            opcodes.push(0x72); // BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB | __DATA
            push_uleb(&mut opcodes, i as u64 * 8);
            opcodes.push(0x90); // BIND_OPCODE_DO_BIND
        }
        if !imports.is_empty() {
            opcodes.push(0); // BIND_OPCODE_DONE
            opcodes.resize(opcodes.len().next_multiple_of(8), 0);
        }
        Self { dylibs, opcodes }
    }
}

pub fn emit_macho_arm64(compiled: &CompiledAarch64, proof_cert: Option<&[u8]>) -> Vec<u8> {
    let nsects: u32 = 2 + u32::from(proof_cert.is_some());
    let seg_pagezero_size: u32 = 72;
    let seg_text_size: u32 = 72 + nsects * 80;
    let seg_linkedit_size: u32 = 72;
    let dyld_info_size: u32 = 48;
    let symtab_size: u32 = 24;
    let dysymtab_size: u32 = 80;
    let dylinker_size: u32 = 32;
    let build_ver_size: u32 = 24;
    let lc_main_size: u32 = 24;
    let codesig_size: u32 = 16;
    let binds = MachoBinds::new(&compiled.c_imports);
    let dylib_size: u32 = binds.dylibs.iter().map(|d| dylib_command_size(d)).sum();
    let seg_data_size: u32 = if compiled.needs_data_segment() {
        72 + 80
    } else {
        0
    };
    let sizeofcmds = seg_pagezero_size
        + seg_text_size
        + seg_data_size
        + seg_linkedit_size
        + dyld_info_size
        + symtab_size
        + dysymtab_size
        + dylinker_size
        + build_ver_size
        + lc_main_size
        + dylib_size
        + codesig_size;

    let text_file_off = align_up(32 + sizeofcmds as usize, 16);
    let text_vaddr = MACHO_TEXT_VMADDR + text_file_off as u64;
    let mut code = compiled.code.clone();
    let const_file_off = align_up(text_file_off + code.len().max(4), 8);
    let const_vaddr = MACHO_TEXT_VMADDR + const_file_off as u64;
    patch_adrp_add_fixups(&mut code, &compiled.code_fixups, text_vaddr, text_vaddr);
    patch_adrp_add_fixups(&mut code, &compiled.rodata_fixups, text_vaddr, const_vaddr);

    let proof_file_off = align_up(const_file_off + compiled.rodata.len(), 8);
    let proof_vaddr = MACHO_TEXT_VMADDR + proof_file_off as u64;
    let proof_len = proof_cert.map_or(0, <[u8]>::len);

    let text_seg_end = align_up(proof_file_off + proof_len, MACHO_PAGE);
    let got_vaddr = MACHO_TEXT_VMADDR + text_seg_end as u64;
    patch_got_fixups(&mut code, &compiled.got_fixups, text_vaddr, got_vaddr);
    let imports_len = compiled.c_imports.len() * 8;
    patch_adrp_add_fixups(
        &mut code,
        &compiled.cb_state_fixups,
        text_vaddr,
        got_vaddr + imports_len as u64,
    );
    let got_len = imports_len + compiled.cb_state_bytes();
    let data_seg_len = align_up(got_len, MACHO_PAGE);
    let linkedit_file_off = text_seg_end + data_seg_len;
    let linkedit_vaddr = MACHO_TEXT_VMADDR + linkedit_file_off as u64;

    // Bind opcodes come first so the signature covers them.
    let sig_file_off = align_up(linkedit_file_off + binds.opcodes.len(), 16);
    // Deterministic size of ad-hoc SHA-256 LC_CODE_SIGNATURE blob at sig_file_off.
    let n_code_slots = sig_file_off.div_ceil(4096);
    let sig_size = 20 + 88 + 8 + n_code_slots * 32;
    let linkedit_file_size = sig_file_off - linkedit_file_off + sig_size;
    let linkedit_vmsize = align_up(linkedit_file_size, MACHO_PAGE);

    let mut out = Vec::with_capacity(sig_file_off + sig_size);
    // mach_header_64 (32 bytes)
    push_u32(&mut out, MH_MAGIC_64);
    push_u32(&mut out, CPU_TYPE_ARM64);
    push_u32(&mut out, CPU_SUBTYPE_ARM64_ALL);
    push_u32(&mut out, MH_EXECUTE);
    push_u32(
        &mut out,
        10 + u32::from(seg_data_size > 0) + binds.dylibs.len() as u32,
    ); // ncmds
    push_u32(&mut out, sizeofcmds);
    push_u32(&mut out, MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE);
    push_u32(&mut out, 0); // reserved

    // 1. LC_SEGMENT_64 __PAGEZERO (72 bytes)
    push_u32(&mut out, LC_SEGMENT_64);
    push_u32(&mut out, seg_pagezero_size);
    push_fixed16(&mut out, b"__PAGEZERO");
    push_u64(&mut out, 0);
    push_u64(&mut out, MACHO_TEXT_VMADDR);
    push_u64(&mut out, 0);
    push_u64(&mut out, 0);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);

    // 2. LC_SEGMENT_64 __TEXT (72 + nsects * 80 bytes)
    push_u32(&mut out, LC_SEGMENT_64);
    push_u32(&mut out, seg_text_size);
    push_fixed16(&mut out, b"__TEXT");
    push_u64(&mut out, MACHO_TEXT_VMADDR);
    push_u64(&mut out, text_seg_end as u64);
    push_u64(&mut out, 0);
    push_u64(&mut out, text_seg_end as u64);
    push_u32(&mut out, 5); // maxprot R|X
    push_u32(&mut out, 5); // initprot R|X
    push_u32(&mut out, nsects);
    push_u32(&mut out, 0);

    // Section 1: __text
    push_fixed16(&mut out, b"__text");
    push_fixed16(&mut out, b"__TEXT");
    push_u64(&mut out, text_vaddr);
    push_u64(&mut out, code.len() as u64);
    push_u32(&mut out, text_file_off as u32);
    push_u32(&mut out, 2);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0x8000_0400);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);

    // Section 2: __const
    push_fixed16(&mut out, b"__const");
    push_fixed16(&mut out, b"__TEXT");
    push_u64(&mut out, const_vaddr);
    push_u64(&mut out, compiled.rodata.len() as u64);
    push_u32(&mut out, const_file_off as u32);
    push_u32(&mut out, 3);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);

    // Optional Section 3: __clarity_proof
    if let Some(proof) = proof_cert {
        push_fixed16(&mut out, b"__clarity_proof");
        push_fixed16(&mut out, b"__TEXT");
        push_u64(&mut out, proof_vaddr);
        push_u64(&mut out, proof.len() as u64);
        push_u32(&mut out, proof_file_off as u32);
        push_u32(&mut out, 3);
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
    }

    // LC_SEGMENT_64 __DATA with the __got that dyld fills (dynamic images only)
    if seg_data_size > 0 {
        push_u32(&mut out, LC_SEGMENT_64);
        push_u32(&mut out, seg_data_size);
        push_fixed16(&mut out, b"__DATA");
        push_u64(&mut out, got_vaddr);
        push_u64(&mut out, data_seg_len as u64);
        push_u64(&mut out, text_seg_end as u64);
        push_u64(&mut out, data_seg_len as u64);
        push_u32(&mut out, 3); // maxprot R|W
        push_u32(&mut out, 3); // initprot R|W
        push_u32(&mut out, 1);
        push_u32(&mut out, 0);

        push_fixed16(&mut out, b"__got");
        push_fixed16(&mut out, b"__DATA");
        push_u64(&mut out, got_vaddr);
        push_u64(&mut out, got_len as u64);
        push_u32(&mut out, text_seg_end as u32);
        push_u32(&mut out, 3); // align 2^3
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u32(&mut out, S_NON_LAZY_SYMBOL_POINTERS);
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
    }

    // 3. LC_SEGMENT_64 __LINKEDIT (72 bytes)
    push_u32(&mut out, LC_SEGMENT_64);
    push_u32(&mut out, seg_linkedit_size);
    push_fixed16(&mut out, b"__LINKEDIT");
    push_u64(&mut out, linkedit_vaddr);
    push_u64(&mut out, linkedit_vmsize as u64);
    push_u64(&mut out, linkedit_file_off as u64);
    push_u64(&mut out, linkedit_file_size as u64);
    push_u32(&mut out, 1); // maxprot R
    push_u32(&mut out, 1); // initprot R
    push_u32(&mut out, 0);
    push_u32(&mut out, 0);

    // 4. LC_DYLD_INFO_ONLY (48 bytes)
    push_u32(&mut out, LC_DYLD_INFO_ONLY);
    push_u32(&mut out, dyld_info_size);
    push_u64(&mut out, 0); // rebase_off, rebase_size
    let has_binds = !binds.opcodes.is_empty();
    push_u32(
        &mut out,
        if has_binds {
            linkedit_file_off as u32
        } else {
            0
        },
    );
    push_u32(&mut out, binds.opcodes.len() as u32);
    for _ in 0..6 {
        push_u32(&mut out, 0); // weak_bind, lazy_bind, export
    }

    // 5. LC_SYMTAB (24 bytes)
    push_u32(&mut out, LC_SYMTAB);
    push_u32(&mut out, symtab_size);
    for _ in 0..4 {
        push_u32(&mut out, 0);
    }

    // 6. LC_DYSYMTAB (80 bytes)
    push_u32(&mut out, LC_DYSYMTAB);
    push_u32(&mut out, dysymtab_size);
    for _ in 0..18 {
        push_u32(&mut out, 0);
    }

    // 7. LC_LOAD_DYLINKER /usr/lib/dyld (32 bytes)
    push_u32(&mut out, LC_LOAD_DYLINKER);
    push_u32(&mut out, dylinker_size);
    push_u32(&mut out, 12);
    out.extend_from_slice(b"/usr/lib/dyld\0");
    out.resize(out.len() + 6, 0);

    // 8. LC_BUILD_VERSION (24 bytes, macOS 13.0 / SDK 14.0)
    push_u32(&mut out, LC_BUILD_VERSION);
    push_u32(&mut out, build_ver_size);
    push_u32(&mut out, 1); // PLATFORM_MACOS
    push_u32(&mut out, 0x000D_0000); // minos 13.0.0
    push_u32(&mut out, 0x000E_0000); // sdk 14.0.0
    push_u32(&mut out, 0); // ntools

    // 9. LC_MAIN (24 bytes)
    push_u32(&mut out, LC_MAIN);
    push_u32(&mut out, lc_main_size);
    push_u64(&mut out, (text_file_off + compiled.entry_offset) as u64);
    push_u64(&mut out, 0);

    // 10. LC_LOAD_DYLIB, libSystem first and then each custom library
    for (i, dylib) in binds.dylibs.iter().enumerate() {
        let (current, compatibility) = if i == 0 {
            (0x0547_0000, 0x0001_0000)
        } else {
            (0, 0) // accept any version
        };
        let end = out.len() + dylib_command_size(dylib) as usize;
        push_u32(&mut out, LC_LOAD_DYLIB);
        push_u32(&mut out, dylib_command_size(dylib));
        push_u32(&mut out, 24);
        push_u32(&mut out, 2); // timestamp
        push_u32(&mut out, current);
        push_u32(&mut out, compatibility);
        out.extend_from_slice(dylib.as_bytes());
        out.resize(end, 0);
    }

    // 11. LC_CODE_SIGNATURE (16 bytes)
    push_u32(&mut out, LC_CODE_SIGNATURE);
    push_u32(&mut out, codesig_size);
    push_u32(&mut out, sig_file_off as u32);
    push_u32(&mut out, sig_size as u32);

    debug_assert_eq!(out.len(), 32 + sizeofcmds as usize);

    out.resize(text_file_off, 0);
    out.extend_from_slice(&code);
    out.resize(const_file_off, 0);
    out.extend_from_slice(&compiled.rodata);
    if let Some(proof) = proof_cert {
        out.resize(proof_file_off, 0);
        out.extend_from_slice(proof);
    }
    out.resize(linkedit_file_off, 0);
    out.extend_from_slice(&binds.opcodes);
    out.resize(sig_file_off, 0);

    let sig = build_adhoc_code_signature(&out, text_seg_end as u64);
    debug_assert_eq!(sig.len(), sig_size);
    out.extend_from_slice(&sig);
    out
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let slice = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes(slice.try_into().ok()?))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes(slice.try_into().ok()?))
}

fn cstr16_eq(field: &[u8], expected: &[u8]) -> bool {
    let end = field.iter().position(|&b| b == 0).unwrap_or(field.len());
    &field[..end] == expected
}

pub fn read_macho_proof_certificate(bytes: &[u8]) -> Option<Vec<u8>> {
    if bytes.len() < 32 {
        return None;
    }
    if read_u32_le(bytes, 0)? != MH_MAGIC_64 {
        return None;
    }
    let ncmds = read_u32_le(bytes, 16)? as usize;
    let sizeofcmds = read_u32_le(bytes, 20)? as usize;
    let cmds_end = 32usize.checked_add(sizeofcmds)?;
    if cmds_end > bytes.len() {
        return None;
    }
    let mut off = 32usize;
    for _ in 0..ncmds {
        if off.checked_add(8)? > cmds_end {
            return None;
        }
        let cmd = read_u32_le(bytes, off)?;
        let cmdsize = read_u32_le(bytes, off + 4)? as usize;
        if cmdsize < 8 {
            return None;
        }
        let next_off = off.checked_add(cmdsize)?;
        if next_off > cmds_end {
            return None;
        }
        if cmd == LC_SEGMENT_64 && cmdsize >= 72 {
            let segname = bytes.get(off + 8..off + 24)?;
            let nsects = read_u32_le(bytes, off + 64)? as usize;
            let sects_bytes = nsects.checked_mul(80)?;
            if 72usize.checked_add(sects_bytes)? > cmdsize {
                return None;
            }
            if cstr16_eq(segname, b"__TEXT") {
                for s in 0..nsects {
                    let s_off = off + 72 + s * 80;
                    let sectname = bytes.get(s_off..s_off + 16)?;
                    if cstr16_eq(sectname, b"__clarity_proof") {
                        let size = usize::try_from(read_u64_le(bytes, s_off + 40)?).ok()?;
                        let file_off = read_u32_le(bytes, s_off + 48)? as usize;
                        let end = file_off.checked_add(size)?;
                        return bytes.get(file_off..end).map(|s| s.to_vec());
                    }
                }
            }
        }
        off = next_off;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::elf::read_embedded_proof_certificate;
    use crate::backend::x86_64::tests::{EXPECTED, RUNTIME_OUTPUT, example, runtime_cases, source};
    use std::fs;
    use std::process::Command;

    const STACK_WORDS: u64 = 16;
    /// Return address of a callback invoked by a mock C function.
    const C_RETURN: u64 = 0x6200_0000;
    /// C-owned buffer returned by the mock `scratch`.
    const SCRATCH: u64 = 0x6500_0000;

    #[derive(Clone, Debug, PartialEq)]
    struct CCallRecord {
        symbol: String,
        ints: Vec<u64>,
        floats: Vec<f64>,
        stack: Vec<u64>,
    }

    /// Scripted `clarity __native-rt`: `make<i>` returns payload `i`, anything else returns nothing.
    #[derive(Clone, Default)]
    struct HostMock {
        payloads: Vec<Vec<u8>>,
        request: Vec<u8>,
        response: Vec<u8>,
        requests: Vec<(String, Vec<u8>)>,
        /// fd -> (pipe index, is write end)
        pipes: BTreeMap<u64, (usize, bool)>,
        transfers: usize,
        exec: Option<HostExec>,
    }

    #[derive(Clone, Debug, PartialEq)]
    struct HostExec {
        argv: Vec<String>,
        pipes: BTreeMap<u64, (usize, bool)>,
    }

    const UNDEFINED_UPPER: u64 = 0xBAD0_BAD0_0000_0000;

    // Pure-Rust AArch64 ELF64 mini-emulator for executing generated ARM64 binaries directly on x86_64.
    #[derive(Clone)]
    struct Aarch64Emu {
        /// Mock shared-library functions by the address the loader put in the GOT.
        imports: BTreeMap<u64, String>,
        c_calls: Vec<CCallRecord>,
        /// Callback pointers kept by `keep_*`, for the matching `relay_*`.
        callbacks: BTreeMap<String, u64>,
        /// Variadic arguments follow Apple's stack-only rule instead of AAPCS64.
        apple_varargs: bool,
        host: HostMock,
        vectors: [[u64; 2]; 32],
        regs: [u64; 32], // regs[31] is SP
        pc: u64,
        n: bool,
        z: bool,
        c: bool,
        v: bool,
        mem: BTreeMap<u64, Vec<u8>>, // 4 KiB pages
        steps: usize,
        collections: usize,
        low_sp: u64,
        writes: usize,
        mapped_bytes: u64,
        mappings: BTreeMap<u64, u64>,
        unmapped: Vec<u64>,
        stdout: Vec<u8>,
        exited: Option<i64>,
        files: BTreeMap<String, Vec<u8>>,
        open_fds: BTreeMap<i64, (String, usize, bool)>,
        next_fd: i64,
        clock_ticks: u64,
    }

    impl Aarch64Emu {
        fn new(entry: u64) -> Self {
            let mut emu = Self {
                imports: BTreeMap::new(),
                c_calls: Vec::new(),
                callbacks: BTreeMap::new(),
                apple_varargs: false,
                host: HostMock::default(),
                vectors: [[0; 2]; 32],
                regs: [0; 32],
                pc: entry,
                n: false,
                z: false,
                c: false,
                v: false,
                mem: BTreeMap::new(),
                steps: 0,
                collections: 0,
                low_sp: u64::MAX,
                writes: 0,
                mapped_bytes: 0,
                mappings: BTreeMap::new(),
                unmapped: Vec::new(),
                stdout: Vec::new(),
                exited: None,
                files: BTreeMap::new(),
                open_fds: BTreeMap::new(),
                next_fd: 3,
                clock_ticks: 1_000,
            };
            emu.regs[31] = 0x7FFF_0000_0000; // SP

            emu
        }
        fn load_macho(image: &[u8]) -> Self {
            let base = MACHO_TEXT_VMADDR + 0x800000;
            let mut cmd = 32;
            let entry = (0..read_u32_le(image, 16).unwrap())
                .find_map(|_| {
                    let start = cmd;
                    cmd += read_u32_le(image, start + 4).unwrap() as usize;
                    (read_u32_le(image, start).unwrap() == LC_MAIN)
                        .then(|| read_u64_le(image, start + 8).unwrap())
                })
                .expect("missing LC_MAIN");
            let mut emu = Self::new(base + entry);
            emu.apple_varargs = true;
            for (i, &byte) in image.iter().enumerate() {
                emu.write_u8(base + i as u64, byte);
            }
            emu
        }
        fn load_elf(elf: &[u8]) -> Result<Self, String> {
            if elf.len() < 64 || &elf[0..4] != b"\x7fELF" {
                return Err("not an ELF image".into());
            }
            let e_machine = u16::from_le_bytes(elf[18..20].try_into().unwrap());
            if e_machine != EM_AARCH64 {
                return Err(format!("expected EM_AARCH64 (183), got {e_machine}"));
            }
            let entry = u64::from_le_bytes(elf[24..32].try_into().unwrap());
            let phoff = u64::from_le_bytes(elf[32..40].try_into().unwrap()) as usize;
            let phentsize = u16::from_le_bytes(elf[54..56].try_into().unwrap()) as usize;
            let phnum = u16::from_le_bytes(elf[56..58].try_into().unwrap()) as usize;

            let mut emu = Self::new(entry);
            for i in 0..phnum {
                let p = phoff + i * phentsize;
                let p_type = u32::from_le_bytes(elf[p..p + 4].try_into().unwrap());
                if p_type == PT_LOAD {
                    let p_offset =
                        u64::from_le_bytes(elf[p + 8..p + 16].try_into().unwrap()) as usize;
                    let p_vaddr = u64::from_le_bytes(elf[p + 16..p + 24].try_into().unwrap());
                    let p_filesz =
                        u64::from_le_bytes(elf[p + 32..p + 40].try_into().unwrap()) as usize;
                    for (j, &byte) in elf[p_offset..p_offset + p_filesz].iter().enumerate() {
                        emu.write_u8(p_vaddr + j as u64, byte);
                    }
                }
            }
            Ok(emu)
        }

        fn read_u8(&self, addr: u64) -> u8 {
            let page = addr & !0xFFF;
            let off = (addr & 0xFFF) as usize;
            self.mem.get(&page).map_or(0, |p| p[off])
        }

        fn write_u8(&mut self, addr: u64, val: u8) {
            let page = addr & !0xFFF;
            let off = (addr & 0xFFF) as usize;
            let entry = self.mem.entry(page).or_insert_with(|| vec![0u8; 4096]);
            entry[off] = val;
        }

        fn read_u32(&self, addr: u64) -> u32 {
            let b = [
                self.read_u8(addr),
                self.read_u8(addr + 1),
                self.read_u8(addr + 2),
                self.read_u8(addr + 3),
            ];
            u32::from_le_bytes(b)
        }

        fn read_u64(&self, addr: u64) -> u64 {
            let mut b = [0u8; 8];
            for (i, slot) in b.iter_mut().enumerate() {
                *slot = self.read_u8(addr + i as u64);
            }
            u64::from_le_bytes(b)
        }

        fn write_u16(&mut self, addr: u64, val: u16) {
            for (i, &b) in val.to_le_bytes().iter().enumerate() {
                self.write_u8(addr + i as u64, b);
            }
        }

        fn write_u32(&mut self, addr: u64, val: u32) {
            for (i, &b) in val.to_le_bytes().iter().enumerate() {
                self.write_u8(addr + i as u64, b);
            }
        }

        fn write_u64(&mut self, addr: u64, val: u64) {
            for (i, &b) in val.to_le_bytes().iter().enumerate() {
                self.write_u8(addr + i as u64, b);
            }
        }

        fn read_x(&self, r: u32) -> u64 {
            if r == 31 { 0 } else { self.regs[r as usize] }
        }

        fn read_x_sp(&self, r: u32) -> u64 {
            self.regs[r as usize]
        }

        fn write_x(&mut self, r: u32, v: u64) {
            if r != 31 {
                self.regs[r as usize] = v;
            }
        }

        fn write_x_sp(&mut self, r: u32, v: u64) {
            self.regs[r as usize] = v;
        }

        fn set_sub_flags(&mut self, a: u64, b: u64) {
            let res = a.wrapping_sub(b);
            self.n = (res as i64) < 0;
            self.z = res == 0;
            self.c = a >= b; // NOT borrow
            let sa = a as i64;
            let sb = b as i64;
            let (_, overflow) = sa.overflowing_sub(sb);
            self.v = overflow;
        }

        fn cond_holds(&self, cc: u32) -> bool {
            match cc & 0xF {
                0x0 => self.z,
                0x1 => !self.z,
                0x2 => self.c,
                0x3 => !self.c,
                0x4 => self.n,
                0x5 => !self.n,
                0x8 => self.c && !self.z,
                0x9 => !self.c || self.z,
                0xA => self.n == self.v,
                0xB => self.n != self.v,
                0xC => !self.z && (self.n == self.v),
                0xD => self.z || (self.n != self.v),
                _ => false,
            }
        }

        fn read_cstr(&self, mut ptr: u64) -> String {
            let mut out = Vec::new();
            loop {
                let b = self.read_u8(ptr);
                if b == 0 {
                    break;
                }
                out.push(b);
                ptr += 1;
            }
            String::from_utf8_lossy(&out).into_owned()
        }

        fn write_cstr(&mut self, addr: u64, s: &str) {
            for (i, b) in s.bytes().chain([0]).enumerate() {
                self.write_u8(addr + i as u64, b);
            }
        }

        // Lay out argc, argv and envp as the kernel does, and pass them in X0..X2 as dyld does.
        fn set_env(&mut self, env: &[&str]) {
            let sp = self.regs[31];
            self.write_u64(sp, 1);
            self.write_u64(sp + 8, sp + 0x800);
            self.write_u64(sp + 16, 0);
            for (i, var) in env.iter().enumerate() {
                let text = sp + 0x1000 + i as u64 * 0x100;
                self.write_cstr(text, var);
                self.write_u64(sp + 24 + i as u64 * 8, text);
            }
            self.write_u64(sp + 24 + env.len() as u64 * 8, 0);
            self.regs[..3].copy_from_slice(&[1, sp + 8, sp + 24]);
        }

        fn bind_imports(&mut self, slots: &[(u64, String)]) {
            for (i, (slot, symbol)) in slots.iter().enumerate() {
                let address = 0x6000_0000 + i as u64 * 16;
                self.write_u64(*slot, address);
                self.imports.insert(address, symbol.clone());
            }
        }

        fn call_import(&mut self, symbol: String) {
            let sp = self.regs[31];
            assert_eq!(sp % 16, 0, "misaligned SP calling {symbol}");
            let floats: Vec<f64> = (0..8).map(|i| f64::from_bits(self.vectors[i][0])).collect();
            let record = CCallRecord {
                symbol: symbol.clone(),
                ints: self.regs[..8].to_vec(),
                floats: floats.clone(),
                stack: (0..STACK_WORDS)
                    .map(|i| self.read_u64(sp + i * 8))
                    .collect(),
            };
            self.c_calls.push(record);
            if let Some(name) = symbol.strip_prefix("relay_") {
                return self.relay(name);
            }
            let (mut x0, mut d0) = (0xdead, f64::NAN);
            match symbol.as_str() {
                name if name.starts_with("keep_") => {
                    self.callbacks.insert(name[5..].into(), self.regs[0]);
                }
                "sort_array" => {
                    x0 = 0x6300_0000;
                    for (i, n) in [42i64, -7, 100, 3, 19, -20].into_iter().enumerate() {
                        self.write_u64(x0 + i as u64 * 8, n as u64);
                    }
                }
                "read_i64" => x0 = self.read_u64(self.regs[0]),
                "scratch" => x0 = SCRATCH,
                "snprintf" => x0 = self.snprintf(),
                "vmix" => {
                    // The by-pointer struct copy is only valid during the call.
                    let big = if self.apple_varargs {
                        self.read_u64(sp + 32)
                    } else {
                        self.regs[3]
                    };
                    for i in [0, 8, 16] {
                        self.write_u64(SCRATCH + 128 + i, self.read_u64(big + i));
                    }
                    x0 = 0;
                }
                "vspill" => x0 = 0,
                "qsort" => self.qsort(),
                "labs" => x0 = (self.regs[0] as i64).unsigned_abs(),
                "sqrt" => d0 = floats[0].sqrt(),
                "negate32" => {
                    x0 = UNDEFINED_UPPER | u64::from((self.regs[0] as u32).wrapping_neg())
                }
                "strlen" => x0 = self.read_cstr(self.regs[0]).len() as u64,
                "greet" => {
                    let text = format!("hi {}", self.read_cstr(self.regs[0]));
                    x0 = 0x6100_0000;
                    self.write_cstr(x0, &text);
                }
                "missing" => x0 = 0,
                "flag" => x0 = 0xBAD0_0000_AB00 | self.regs[0], // only the low byte is defined
                "mix" => {}
                other => panic!("unexpected import {other}"),
            }
            self.clobber_volatile();
            self.regs[0] = x0;
            self.vectors[0][0] = d0.to_bits();
            self.pc = self.regs[30];
        }

        // Only X19..X29, SP and the low halves of D8..D15 survive an AAPCS64 call.
        fn clobber_volatile(&mut self) {
            self.regs[..19].fill(0xBAD0_BAD0_BAD0);
            for (i, v) in self.vectors.iter_mut().enumerate() {
                if (8..16).contains(&i) {
                    v[1] = 0xBAD;
                } else {
                    *v = [0xBAD; 2];
                }
            }
        }

        // Call back into generated code as compiled C would: callee-saved registers are
        // spilled, reused for C values, and must come back unchanged.
        fn call_back(&mut self, target: u64, stack: &[u64]) {
            let outer = self.clone_registers();
            let saved = self.regs[31] - 96;
            for (i, r) in (19..=30).enumerate() {
                self.write_u64(saved + i as u64 * 8, self.regs[r]);
            }
            for r in 19..=29 {
                self.regs[r] = 0xC0DE_0000 + r as u64;
            }
            for d in 8..16 {
                self.vectors[d][0] = 0xF10A_0000 + d as u64;
            }
            self.regs[31] = saved - (stack.len() as u64 * 8).next_multiple_of(16);
            for (i, &word) in stack.iter().enumerate() {
                self.write_u64(self.regs[31] + i as u64 * 8, word);
            }
            let sp = self.regs[31];
            self.regs[30] = C_RETURN;
            self.pc = target;
            self.run(2_000_000).unwrap();
            assert_eq!((self.pc, self.regs[31]), (C_RETURN, sp));
            for r in 19..=29 {
                assert_eq!(self.regs[r], 0xC0DE_0000 + r as u64, "X{r}");
                self.regs[r] = outer.0[r];
            }
            for d in 8..16 {
                assert_eq!(self.vectors[d][0], 0xF10A_0000 + d as u64, "D{d}");
                self.vectors[d] = outer.1[d];
            }
            self.regs[30] = outer.0[30];
            self.regs[31] = outer.0[31];
        }

        fn clone_registers(&self) -> ([u64; 32], [[u64; 2]; 32]) {
            (self.regs, self.vectors)
        }

        // Tail-forward every argument register and stack word to the kept callback.
        fn relay(&mut self, name: &str) {
            let target = self.callbacks[name];
            let stack = self.c_calls.last().unwrap().stack.clone();
            let result = self.regs[8];
            const GUARD: u64 = 0xA5;
            let own = 0x6400_0000;
            if name == "wide" {
                for i in 0..32 {
                    self.write_u8(own + i, GUARD as u8);
                }
                self.regs[8] = own;
            }
            // C leaves the upper half of 32-bit argument and result registers undefined.
            let words = name.starts_with("words");
            if words {
                for r in &mut self.regs[..8] {
                    *r = UNDEFINED_UPPER | u64::from(*r as u32);
                }
            }
            self.call_back(target, &stack);
            let (mut x, d) = (self.regs, self.vectors);
            if words {
                x[0] = UNDEFINED_UPPER | u64::from(x[0] as u32);
            }
            if name == "wide" {
                for i in 0..32 {
                    let byte = self.read_u8(own + i);
                    if i < 17 {
                        self.write_u8(result + i, byte);
                    } else {
                        assert_eq!(u64::from(byte), GUARD, "wrote past a 17-byte result");
                    }
                }
            }
            self.clobber_volatile();
            self.regs[..2].copy_from_slice(&x[..2]);
            self.vectors[..4].copy_from_slice(&d[..4]);
            self.pc = self.regs[30];
        }

        // snprintf(buf, cap, fmt, ...) for %s, %lld and %.2f, reading `va_arg` as each OS does.
        fn snprintf(&mut self) -> u64 {
            let (buf, cap, sp) = (self.regs[0], self.regs[1], self.regs[31]);
            let (mut x, mut d, mut stack) = if self.apple_varargs {
                (8, 8, sp)
            } else {
                (3, 0, sp)
            };
            let mut next = |emu: &Self, float: bool| {
                let register = if float { &mut d } else { &mut x };
                if *register < 8 {
                    *register += 1;
                    let i = *register - 1;
                    return if float {
                        emu.vectors[i][0]
                    } else {
                        emu.regs[i]
                    };
                }
                stack += 8;
                emu.read_u64(stack - 8)
            };
            let format = self.read_cstr(self.regs[2]);
            let mut rest = format.as_str();
            let mut out = String::new();
            while let Some(c) = rest.chars().next() {
                if let Some(r) = rest.strip_prefix("%s") {
                    out += &self.read_cstr(next(self, false));
                    rest = r;
                } else if let Some(r) = rest.strip_prefix("%lld") {
                    out += &(next(self, false) as i64).to_string();
                    rest = r;
                } else if let Some(r) = rest.strip_prefix("%.2f") {
                    out += &format!("{:.2}", f64::from_bits(next(self, true)));
                    rest = r;
                } else {
                    assert_ne!(c, '%', "unsupported format {format}");
                    out.push(c);
                    rest = &rest[c.len_utf8()..];
                }
            }
            assert!((out.len() as u64) < cap);
            self.write_cstr(buf, &out);
            out.len() as u64
        }

        fn qsort(&mut self) {
            let [base, count, size, compare] = self.regs[..4] else {
                unreachable!()
            };
            assert_eq!(size, 8);
            for i in 1..count {
                for j in (1..=i).rev() {
                    let (a, b) = (base + (j - 1) * 8, base + j * 8);
                    self.clobber_volatile();
                    self.regs[..2].copy_from_slice(&[a, b]);
                    self.call_back(compare, &[]);
                    if self.regs[0] as i32 <= 0 {
                        break;
                    }
                    let (x, y) = (self.read_u64(a), self.read_u64(b));
                    self.write_u64(a, y);
                    self.write_u64(b, x);
                }
            }
        }

        // Answer the pending request the way `crate::native_rt` frames it.
        fn host_respond(&mut self) {
            let request = std::mem::take(&mut self.host.request);
            let mut rest = request.as_slice();
            let mut take_str = || {
                let len = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
                let text = String::from_utf8(rest[4..4 + len].to_vec()).unwrap();
                rest = &rest[4 + len..];
                text
            };
            assert_eq!(take_str(), "test:host");
            let func = take_str();
            self.host.response = match func.strip_prefix("make") {
                Some(i) => self.host.payloads[i.parse::<usize>().unwrap()].clone(),
                None => vec![0],
            };
            self.host.requests.push((func, rest.to_vec()));
        }

        // Pipes, fork and exec. Transfers are short and sometimes interrupted.
        fn host_svc(&mut self, nr: u64, darwin: bool) -> Result<bool, String> {
            let fd = self.regs[0];
            match nr {
                59 => {
                    let index = self.host.pipes.len() / 2;
                    let fds = [self.next_fd as u64, self.next_fd as u64 + 1];
                    self.next_fd += 2;
                    self.host.pipes.insert(fds[0], (index, false));
                    self.host.pipes.insert(fds[1], (index, true));
                    if darwin {
                        self.regs[..2].copy_from_slice(&fds);
                    } else {
                        self.write_u32(self.regs[0], fds[0] as u32);
                        self.write_u32(self.regs[0] + 4, fds[1] as u32);
                        self.regs[0] = 0;
                    }
                }
                220 => {
                    let mut child = self.clone();
                    child.pc += 4;
                    if darwin {
                        child.regs[..2].copy_from_slice(&[7, 1]);
                    } else {
                        assert_eq!(&self.regs[..5], &[17, 0, 0, 0, 0]);
                        child.regs[0] = 0;
                    }
                    child.run(100_000)?;
                    self.host.exec = child.host.exec;
                    self.regs[0] = 4242;
                    if darwin {
                        self.regs[1] = 0;
                    }
                }
                24 => {
                    assert_ne!(fd, self.regs[1]);
                    let end = self.host.pipes[&fd];
                    self.host.pipes.insert(self.regs[1], end);
                    self.regs[0] = self.regs[1];
                }
                221 => {
                    let mut argv = Vec::new();
                    let mut p = self.regs[1];
                    while self.read_u64(p) != 0 {
                        argv.push(self.read_cstr(self.read_u64(p)));
                        p += 8;
                    }
                    assert_eq!(argv[0], self.read_cstr(self.regs[0]));
                    self.host.exec = Some(HostExec {
                        argv,
                        pipes: self.host.pipes.clone(),
                    });
                    self.exited = Some(0);
                }
                57 if self.host.pipes.remove(&fd).is_some() => self.regs[0] = 0,
                63 | 64 if self.host.pipes.contains_key(&fd) => {
                    self.host.transfers += 1;
                    if self.host.transfers.is_multiple_of(7) {
                        self.c = true;
                        self.regs[0] = if darwin { 4 } else { -4i64 as u64 };
                        return Ok(true);
                    }
                    let (buf, len) = (self.regs[1], self.regs[2].min(5));
                    if nr == 64 {
                        assert_eq!(self.host.pipes[&fd], (0, true));
                        for i in 0..len {
                            let byte = self.read_u8(buf + i);
                            self.host.request.push(byte);
                        }
                        self.regs[0] = len;
                    } else {
                        assert_eq!(self.host.pipes[&fd], (1, false));
                        if self.host.response.is_empty() {
                            self.host_respond();
                        }
                        let n = (len as usize).min(self.host.response.len());
                        for (i, byte) in self
                            .host
                            .response
                            .drain(..n)
                            .collect::<Vec<_>>()
                            .into_iter()
                            .enumerate()
                        {
                            self.write_u8(buf + i as u64, byte);
                        }
                        self.regs[0] = n as u64;
                    }
                    if darwin {
                        self.regs[1] = 0;
                    }
                }
                _ => return Ok(false),
            }
            Ok(true)
        }

        fn handle_svc(&mut self, darwin: bool) -> Result<(), String> {
            let nr = if darwin {
                self.c = false;
                match self.regs[16] {
                    197 => 222,
                    73 => 215,
                    4 => 64,
                    1 => 93,
                    42 => 59,
                    2 => 220,
                    90 => 24,
                    6 => 57,
                    59 => 221,
                    3 => 63,
                    n => return Err(format!("unsupported Darwin syscall {n}")),
                }
            } else {
                self.regs[8]
            };
            if self.host_svc(nr, darwin)? {
                return Ok(());
            }
            match nr {
                56 => {
                    // openat(dirfd, path, flags, mode)
                    let path = self.read_cstr(self.regs[1]);
                    let flags = self.regs[2];
                    let write_mode = (flags & 3) != 0;
                    if write_mode {
                        self.files.insert(path.clone(), Vec::new());
                        let fd = self.next_fd;
                        self.next_fd += 1;
                        self.open_fds.insert(fd, (path, 0, true));
                        self.regs[0] = fd as u64;
                    } else if self.files.contains_key(&path) {
                        let fd = self.next_fd;
                        self.next_fd += 1;
                        self.open_fds.insert(fd, (path, 0, false));
                        self.regs[0] = fd as u64;
                    } else {
                        self.regs[0] = (-2i64) as u64;
                    }
                }
                57 => {
                    // close(fd)
                    let fd = self.regs[0] as i64;
                    self.open_fds.remove(&fd);
                    self.regs[0] = 0;
                }
                63 => {
                    // read(fd, buf, len)
                    let fd = self.regs[0] as i64;
                    let buf = self.regs[1];
                    let len = self.regs[2] as usize;
                    if let Some((path, pos, _)) = self.open_fds.get(&fd).cloned() {
                        let data = self.files.get(&path).cloned().unwrap_or_default();
                        let avail = data.len().saturating_sub(pos).min(len);
                        for i in 0..avail {
                            self.write_u8(buf + i as u64, data[pos + i]);
                        }
                        self.open_fds.insert(fd, (path, pos + avail, false));
                        self.regs[0] = avail as u64;
                    } else {
                        self.regs[0] = 0;
                    }
                }
                64 => {
                    self.writes += 1;
                    // write(fd, buf, len)
                    let fd = self.regs[0] as i64;
                    let buf = self.regs[1];
                    let len = self.regs[2] as usize;
                    let mut bytes = Vec::with_capacity(len);
                    for i in 0..len {
                        bytes.push(self.read_u8(buf + i as u64));
                    }
                    if fd == 1 || fd == 2 {
                        self.stdout.extend_from_slice(&bytes);
                    } else if let Some((path, pos, true)) = self.open_fds.get(&fd).cloned() {
                        self.files
                            .entry(path.clone())
                            .or_default()
                            .extend_from_slice(&bytes);
                        self.open_fds.insert(fd, (path, pos + len, true));
                    }
                    self.regs[0] = len as u64;
                }
                93 | 94 => {
                    // exit(code), exit_group(code)
                    self.exited = Some(self.regs[0] as i64);
                }
                113 => {
                    // clock_gettime(clk_id, timespec_ptr)
                    let ts_ptr = self.regs[1];
                    self.clock_ticks += 5;
                    let sec = self.clock_ticks / 1000;
                    let nsec = (self.clock_ticks % 1000) * 1_000_000;
                    self.write_u64(ts_ptr, sec);
                    self.write_u64(ts_ptr + 8, nsec);
                    self.regs[0] = 0;
                }
                215 => {
                    assert_eq!(self.mappings.remove(&self.regs[0]), Some(self.regs[1]));
                    self.unmapped.push(self.regs[1]);
                    self.regs[0] = 0;
                }
                222 => {
                    assert_eq!(self.regs[2], 3);
                    assert_eq!(self.regs[3], if darwin { 0x1002 } else { 0x22 });
                    self.regs[0] = 0x1000_0000 + self.mapped_bytes;
                    self.mappings.insert(self.regs[0], self.regs[1]);
                    self.mapped_bytes += self.regs[1].next_multiple_of(PAGE_BYTES);
                }
                other => {
                    return Err(format!(
                        "unsupported emulated Linux AArch64 syscall {other}"
                    ));
                }
            }
            Ok(())
        }

        fn vector_instruction(&mut self, w: u32, rd: u32, rn: u32, rm: u32) -> bool {
            let (d, n, m) = (rd as usize, rn as usize, rm as usize);
            let [x, y] = self.vectors[n];
            let [u, v] = self.vectors[m];
            let (a, b) = (f64::from_bits(x), f64::from_bits(u));

            if matches!(w & 0xffc0_0000, 0x6d00_0000 | 0x6d40_0000) {
                let offset = ((w as i32) << 10) >> 25;
                let ptr = self
                    .read_x_sp(rn)
                    .wrapping_add_signed(i64::from(offset) * 8);
                let other = ((w >> 10) & 31) as usize;
                for (r, addr) in [(d, ptr), (other, ptr + 8)] {
                    if w & (1 << 22) == 0 {
                        self.write_u64(addr, self.vectors[r][0]);
                    } else {
                        self.vectors[r] = [self.read_u64(addr), 0];
                    }
                }
                return true;
            }
            if w == 0xAC81_0400 {
                let ptr = self.read_x(X0);
                for (i, lane) in [x, y, self.vectors[1][0], self.vectors[1][1]]
                    .into_iter()
                    .enumerate()
                {
                    self.write_u64(ptr + i as u64 * 8, lane);
                }
                self.write_x(X0, ptr + 32);
                return true;
            }
            if matches!(w & 0xFFC0_0000, 0xACC0_0000 | 0xAD40_0000) {
                let base = self.read_x(rn);
                let delta = ((w as i32) << 10 >> 25) as i64 * 16;
                let post = w & 0xFFC0_0000 == 0xACC0_0000;
                let ptr = if post {
                    base
                } else {
                    base.wrapping_add_signed(delta)
                };
                let other = ((w >> 10) & 31) as usize;
                self.vectors[d] = [self.read_u64(ptr), self.read_u64(ptr + 8)];
                self.vectors[other] = [self.read_u64(ptr + 16), self.read_u64(ptr + 24)];
                if post {
                    self.write_x(rn, base.wrapping_add_signed(delta));
                }
                return true;
            }
            if w & 0xffc0_0000 == 0x3dc0_0000 {
                let base = self.read_x_sp(rn) + u64::from((w >> 10) & 4095) * 16;
                self.vectors[d] = [self.read_u64(base), self.read_u64(base + 8)];
                return true;
            }
            if w & 0xFFC0_0000 == 0xFD00_0000 {
                let imm = ((w >> 10) & 0xFFF) as u64 * 8;
                self.write_u64(self.read_x_sp(rn) + imm, self.vectors[d][0]);
                return true;
            }
            if w & 0xFFC0_0000 == 0xFD40_0000 {
                let imm = ((w >> 10) & 0xFFF) as u64 * 8;
                self.vectors[d] = [self.read_u64(self.read_x_sp(rn) + imm), 0];
                return true;
            }
            if w & 0xFFE0_0C00 == 0x1E60_0C00 {
                let cond = (w >> 12) & 0xF;
                self.vectors[d] = [if self.cond_holds(cond) { x } else { u }, 0];
                return true;
            }
            match w & 0xFFFF_FC00 {
                0x9e62_0000 => self.vectors[d] = [(self.read_x(rn) as i64 as f64).to_bits(), 0],
                0x6e18_0400 => self.vectors[d][1] = x,
                0x4e08_0400 => self.vectors[d] = [x, x],
                0x6ee0_f800 => self.vectors[d] = [x, y].map(|b| b ^ (1 << 63)),
                0x4e08_0c00 => self.vectors[d] = [self.read_x(rn); 2],
                0x5e18_0400 => self.vectors[d] = [y, 0],
                0x4e61_9800 => {
                    self.vectors[d] = [x, y].map(|z| f64::from_bits(z).floor().to_bits())
                }
                0x9E67_0000 => self.vectors[d] = [self.read_x(rn), 0],
                0x9E66_0000 => self.write_x(rd, x),
                0x9E78_0000 => self.write_x(rd, (a as i64) as u64),
                0x1E60_4000 => self.vectors[d] = [x, 0],
                0x1E61_4000 => self.vectors[d] = [(-a).to_bits(), 0],
                0x5EF1_B800 => self.vectors[d] = [x.wrapping_add(y), 0],
                0x7E70_D800 => self.vectors[d] = [(a + f64::from_bits(y)).to_bits(), 0],
                _ => match w & 0xFFE0_FC00 {
                    0x6e60_1c00 => {
                        self.vectors[d] = std::array::from_fn(|i| {
                            let mask = self.vectors[d][i];
                            (mask & self.vectors[n][i]) | (!mask & self.vectors[m][i])
                        })
                    }
                    0x4ea0_1c00 => self.vectors[d] = [x | u, y | v],
                    0x4e20_1c00 => self.vectors[d] = [x & u, y & v],
                    op @ (0x4e60_cc00 | 0x4ee0_cc00 | 0x6e60_dc00 | 0x6e60_e400 | 0x6ee0_e400
                    | 0x4e60_e400 | 0x6e60_fc00 | 0x4ee0_d400) => {
                        self.vectors[d] = std::array::from_fn(|i| {
                            let a = f64::from_bits(self.vectors[n][i]);
                            let b = f64::from_bits(self.vectors[m][i]);
                            let c = f64::from_bits(self.vectors[d][i]);
                            match op {
                                0x4e60_cc00 => a.mul_add(b, c),
                                0x4ee0_cc00 => (-a).mul_add(b, c),
                                0x6e60_dc00 => a * b,
                                0x6e60_fc00 => a / b,
                                0x6ee0_e400 => return if a > b { u64::MAX } else { 0 },
                                0x4e60_e400 => return if a == b { u64::MAX } else { 0 },
                                0x6e60_e400 => return if a >= b { u64::MAX } else { 0 },
                                _ => a - b,
                            }
                            .to_bits()
                        });
                    }
                    0x6E20_1C00 => self.vectors[d] = [x ^ u, y ^ v],
                    0x4EE0_8400 => self.vectors[d] = [x.wrapping_add(u), y.wrapping_add(v)],
                    0x4E60_D400 => {
                        self.vectors[d] = [
                            (a + b).to_bits(),
                            (f64::from_bits(y) + f64::from_bits(v)).to_bits(),
                        ]
                    }
                    0x1E60_2000 => {
                        self.n = a < b;
                        self.z = a == b;
                        self.v = a.is_nan() || b.is_nan();
                        self.c = !self.n;
                    }
                    0x1E60_2800 => self.vectors[d] = [(a + b).to_bits(), 0],
                    0x1E60_3800 => self.vectors[d] = [(a - b).to_bits(), 0],
                    0x1E60_0800 => self.vectors[d] = [(a * b).to_bits(), 0],
                    0x1E60_1800 => self.vectors[d] = [(a / b).to_bits(), 0],
                    _ => return false,
                },
            }
            true
        }

        fn run(&mut self, max_steps: usize) -> Result<i64, String> {
            for _ in 0..max_steps {
                if let Some(code) = self.exited {
                    return Ok(code);
                }
                if self.pc == C_RETURN {
                    return Ok(0);
                }
                self.steps += 1;
                self.low_sp = self.low_sp.min(self.regs[31]);
                if let Some(symbol) = self.imports.get(&self.pc).cloned() {
                    self.call_import(symbol);
                    continue;
                }
                let insn = self.read_u32(self.pc);
                let next_pc = self.pc + 4;
                let rd = insn & 0x1F;
                let rn = (insn >> 5) & 0x1F;
                let rm = (insn >> 16) & 0x1F;

                if insn == 0xd503_201f || self.vector_instruction(insn, rd, rn, rm) {
                    self.pc = next_pc;
                    continue;
                }
                if insn & 0xffe0_fc00 == 0xf820_7800 {
                    self.write_u64(self.read_x_sp(rn) + self.read_x(rm) * 8, self.read_x(rd));
                    self.pc = next_pc;
                    continue;
                }
                if insn & 0xffa0_0000 == 0xca00_0000 {
                    let amount = (insn >> 10) & 63;
                    let rhs = if insn & (1 << 22) == 0 {
                        self.read_x(rm) << amount
                    } else {
                        self.read_x(rm) >> amount
                    };
                    self.write_x(rd, self.read_x(rn) ^ rhs);
                    self.pc = next_pc;
                    continue;
                }
                if insn & 0xFFE0_FC00 == 0xF860_7800 {
                    self.write_x(rd, self.read_u64(self.read_x(rn) + 8 * self.read_x(rm)));
                    self.pc = next_pc;
                    continue;
                }
                if insn & 0xFFFF_FC1F == 0xF240_001F {
                    self.z = self.read_x(rn) & 1 == 0;
                    self.n = false;
                    self.c = false;
                    self.v = false;
                    self.pc = next_pc;
                    continue;
                }
                if insn & 0xFFFF_FC00 == 0x9240_1C00 {
                    self.write_x(rd, self.read_x(rn) & 0xFF);
                    self.pc = next_pc;
                    continue;
                }
                if matches!(insn & 0xFFFF_FC00, 0x9240_F800 | 0xD241_0000) {
                    let x = self.read_x(rn);
                    self.write_x(
                        rd,
                        if insn >> 30 == 2 {
                            x & i64::MAX as u64
                        } else {
                            x ^ (1 << 63)
                        },
                    );
                    self.pc = next_pc;
                    continue;
                }
                // RET
                if insn == 0xD65F_03C0 {
                    self.pc = self.regs[30];
                    continue;
                }
                // BLR Xn
                if (insn & 0xFFFF_FC1F) == 0xD63F_0000 {
                    self.regs[30] = next_pc;
                    self.pc = self.read_x(rn);
                    continue;
                }
                // SVC #imm16
                if (insn & 0xFFE0_001F) == 0xD400_0001 {
                    self.handle_svc((insn >> 5) & 0xffff == 0x80)?;
                    self.pc = next_pc;
                    continue;
                }
                // BRK #imm16
                if (insn & 0xFFE0_001F) == 0xD420_0000 {
                    return Err(format!("AArch64 trap BRK #{}", (insn >> 5) & 0xFFFF));
                }
                // B / BL
                if (insn & 0x7C00_0000) == 0x1400_0000 {
                    let is_bl = (insn >> 31) != 0;
                    let imm26 = ((insn & 0x03FF_FFFF) as i32) << 6 >> 6;
                    if is_bl {
                        self.regs[30] = next_pc;
                    }
                    self.pc = (self.pc as i64 + i64::from(imm26) * 4) as u64;
                    continue;
                }
                // B.cond
                if (insn & 0xFF00_0010) == 0x5400_0000 {
                    let cc = insn & 0xF;
                    let imm19 = (((insn >> 5) & 0x7FFFF) as i32) << 13 >> 13;
                    if self.cond_holds(cc) {
                        self.pc = (self.pc as i64 + i64::from(imm19) * 4) as u64;
                    } else {
                        self.pc = next_pc;
                    }
                    continue;
                }
                // CBZ / CBNZ (64-bit)
                if (insn & 0xFE00_0000) == 0xB400_0000 {
                    let is_nz = ((insn >> 24) & 1) != 0;
                    let imm19 = (((insn >> 5) & 0x7FFFF) as i32) << 13 >> 13;
                    let val = self.read_x(rd);
                    let take = if is_nz { val != 0 } else { val == 0 };
                    if take {
                        self.pc = (self.pc as i64 + i64::from(imm19) * 4) as u64;
                    } else {
                        self.pc = next_pc;
                    }
                    continue;
                }
                // ADRP (PC-relative 4 KiB page address)
                if (insn & 0x9F00_0000) == 0x9000_0000 {
                    let immlo = (insn >> 29) & 0x3;
                    let immhi = (insn >> 5) & 0x7_FFFF;
                    let imm21 = (((immhi << 2) | immlo) as i32) << 11 >> 11;
                    let page = (self.pc & !0xFFF).wrapping_add((i64::from(imm21) << 12) as u64);
                    self.write_x(rd, page);
                    self.pc = next_pc;
                    continue;
                }
                // MOVZ / MOVK (64-bit)
                if (insn & 0xFF80_0000) == 0xD280_0000 {
                    let hw = ((insn >> 21) & 3) * 16;
                    let imm16 = u64::from((insn >> 5) & 0xFFFF);
                    self.write_x(rd, imm16 << hw);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFF80_0000) == 0xF280_0000 {
                    let hw = ((insn >> 21) & 3) * 16;
                    let imm16 = u64::from((insn >> 5) & 0xFFFF);
                    let cur = self.read_x(rd) & !(0xFFFFu64 << hw);
                    self.write_x(rd, cur | (imm16 << hw));
                    self.pc = next_pc;
                    continue;
                }
                // ADD / SUB immediate (64-bit, with optional LSL #12, SP-aware)
                if (insn & 0xFF80_0000) == 0x9100_0000 {
                    let shift = if ((insn >> 22) & 1) != 0 { 12 } else { 0 };
                    let imm = u64::from((insn >> 10) & 0xFFF) << shift;
                    let res = self.read_x_sp(rn).wrapping_add(imm);
                    self.write_x_sp(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFF80_0000) == 0xD100_0000 {
                    let shift = if ((insn >> 22) & 1) != 0 { 12 } else { 0 };
                    let imm = u64::from((insn >> 10) & 0xFFF) << shift;
                    let res = self.read_x_sp(rn).wrapping_sub(imm);
                    self.write_x_sp(rd, res);
                    self.pc = next_pc;
                    continue;
                }

                if insn & 0xFFE0_FC00 == 0x9B40_7C00 {
                    let product =
                        (self.read_x(rn) as i64 as i128) * (self.read_x(rm) as i64 as i128);
                    self.write_x(rd, (product >> 64) as u64);
                    self.pc = next_pc;
                    continue;
                } else if insn & 0xFFE0_FC00 == 0x9BC0_7C00 {
                    let product = u128::from(self.read_x(rn)) * u128::from(self.read_x(rm));
                    self.write_x(rd, (product >> 64) as u64);
                    self.pc = next_pc;
                    continue;
                } else if insn & 0xFFFF_FC00 == 0x9340_7C00 {
                    // SXTW
                    self.write_x(rd, self.read_x(rn) as i32 as i64 as u64);
                    self.pc = next_pc;
                    continue;
                } else if insn & 0xBFC0_0000 == 0x9340_0000 {
                    let r = (insn >> 16) & 63;
                    let end = (insn >> 10) & 63;
                    let x = self.read_x(rn);
                    let res = if end < r {
                        x << (64 - r)
                    } else if insn >> 30 & 1 == 0 {
                        (x as i64 >> r) as u64
                    } else {
                        x >> r
                    };
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                } else if insn & 0xFF80_0000 == 0xB100_0000 {
                    let a = self.read_x_sp(rn);
                    let b =
                        u64::from((insn >> 10) & 4095) << if insn >> 22 & 1 == 1 { 12 } else { 0 };
                    let (v, carry) = a.overflowing_add(b);
                    self.n = v >> 63 != 0;
                    self.z = v == 0;
                    self.c = carry;
                    self.v = (!(a ^ b) & (a ^ v)) >> 63 != 0;
                    self.write_x(rd, v);
                    self.pc = next_pc;
                    continue;
                } else if insn & 0xFFE0_FC00 == 0x8B20_6000 {
                    self.write_x_sp(rd, self.read_x_sp(rn).wrapping_add(self.read_x(rm)));
                    self.pc = next_pc;
                    continue;
                }
                // SUBS immediate (CMP Xn, #imm12)
                if (insn & 0xFF80_0000) == 0xF100_0000 {
                    let shift = if ((insn >> 22) & 1) != 0 { 12 } else { 0 };
                    let imm = u64::from((insn >> 10) & 0xFFF) << shift;
                    let a = self.read_x_sp(rn);
                    self.set_sub_flags(a, imm);
                    self.write_x(rd, a.wrapping_sub(imm));
                    self.pc = next_pc;
                    continue;
                }
                if insn & 0xFFE0_FC00 == 0x8B40_FC00 {
                    self.write_x(rd, self.read_x(rn).wrapping_add(self.read_x(rm) >> 63));
                    self.pc = next_pc;
                    continue;
                }
                // ADD / SUB / SUBS shifted register (shift=0)
                if (insn & 0xFFE0_0000) == 0x8B00_0000 {
                    let res = self
                        .read_x(rn)
                        .wrapping_add(self.read_x(rm) << ((insn >> 10) & 63));
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFE0_FC00) == 0xCB00_0000 {
                    let res = self.read_x(rn).wrapping_sub(self.read_x(rm));
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFE0_FC00) == 0xEB00_0000 {
                    let a = self.read_x(rn);
                    let b = self.read_x(rm);
                    self.set_sub_flags(a, b);
                    self.write_x(rd, a.wrapping_sub(b));
                    self.pc = next_pc;
                    continue;
                }
                // AND / ORR shifted register
                if (insn & 0xFFE0_FC00) == 0x8A00_0000 {
                    let res = self.read_x(rn) & self.read_x(rm);
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFE0_FC00) == 0xAA00_0000 {
                    let res = self.read_x(rn) | self.read_x(rm);
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                // MADD (MUL) / MSUB
                if (insn & 0xFFE0_8000) == 0x9B00_0000 {
                    let ra = (insn >> 10) & 0x1F;
                    let res = self
                        .read_x(ra)
                        .wrapping_add(self.read_x(rn).wrapping_mul(self.read_x(rm)));
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFE0_8000) == 0x9B00_8000 {
                    let ra = (insn >> 10) & 0x1F;
                    let res = self
                        .read_x(ra)
                        .wrapping_sub(self.read_x(rn).wrapping_mul(self.read_x(rm)));
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                // SDIV / UDIV / LSLV / LSRV
                if (insn & 0xFFE0_FC00) == 0x9AC0_0C00 {
                    let a = self.read_x(rn) as i64;
                    let b = self.read_x(rm) as i64;
                    let res = if b == 0 { 0 } else { a.wrapping_div(b) as u64 };
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFE0_FC00) == 0x9AC0_0800 {
                    let a = self.read_x(rn);
                    let b = self.read_x(rm);
                    let res = if b == 0 { 0 } else { a / b };
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFE0_FC00) == 0x9AC0_2000 {
                    let res = self.read_x(rn).wrapping_shl((self.read_x(rm) & 63) as u32);
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFE0_FC00) == 0x9AC0_2400 {
                    let res = self.read_x(rn).wrapping_shr((self.read_x(rm) & 63) as u32);
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                // CSEL / CSINC (CSET)
                if (insn & 0xFFE0_0C00) == 0x9A80_0000 {
                    let cc = (insn >> 12) & 0xF;
                    let res = if self.cond_holds(cc) {
                        self.read_x(rn)
                    } else {
                        self.read_x(rm)
                    };
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFE0_0C00) == 0x9A80_0400 {
                    let cc = (insn >> 12) & 0xF;
                    let res = if self.cond_holds(cc) {
                        self.read_x(rn)
                    } else {
                        self.read_x(rm).wrapping_add(1)
                    };
                    self.write_x(rd, res);
                    self.pc = next_pc;
                    continue;
                }
                // LDR / STR (64-bit unsigned offset)
                if (insn & 0xFFC0_0000) == 0xF940_0000 {
                    let imm = u64::from((insn >> 10) & 0xFFF) * 8;
                    let val = self.read_u64(self.read_x_sp(rn).wrapping_add(imm));
                    self.write_x(rd, val);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFC0_0000) == 0xF900_0000 {
                    let imm = u64::from((insn >> 10) & 0xFFF) * 8;
                    let addr = self.read_x_sp(rn).wrapping_add(imm);
                    self.write_u64(addr, self.read_x(rd));
                    self.pc = next_pc;
                    continue;
                }
                // LDRSW, then LDRB / STRB / STRH / STR W
                if (insn & 0xFFC0_0000) == 0xB980_0000 {
                    let imm = u64::from((insn >> 10) & 0xFFF) * 4;
                    let val = self.read_u32(self.read_x_sp(rn).wrapping_add(imm)) as i32;
                    self.write_x(rd, i64::from(val) as u64);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFC0_0000) == 0x3940_0000 {
                    let imm = u64::from((insn >> 10) & 0xFFF);
                    let val = u64::from(self.read_u8(self.read_x_sp(rn).wrapping_add(imm)));
                    self.write_x(rd, val);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFC0_0000) == 0xB940_0000 {
                    let imm = u64::from((insn >> 10) & 0xFFF) * 4;
                    let val = u64::from(self.read_u32(self.read_x_sp(rn).wrapping_add(imm)));
                    self.write_x(rd, val);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFC0_0000) == 0x3900_0000 {
                    let imm = u64::from((insn >> 10) & 0xFFF);
                    let addr = self.read_x_sp(rn).wrapping_add(imm);
                    self.write_u8(addr, self.read_x(rd) as u8);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFC0_0000) == 0x7900_0000 {
                    let imm = u64::from((insn >> 10) & 0xFFF) * 2;
                    let addr = self.read_x_sp(rn).wrapping_add(imm);
                    self.write_u16(addr, self.read_x(rd) as u16);
                    self.pc = next_pc;
                    continue;
                }
                if (insn & 0xFFC0_0000) == 0xB900_0000 {
                    let imm = u64::from((insn >> 10) & 0xFFF) * 4;
                    let addr = self.read_x_sp(rn).wrapping_add(imm);
                    self.write_u32(addr, self.read_x(rd) as u32);
                    self.pc = next_pc;
                    continue;
                }
                // STP pre-index (64-bit)
                if (insn & 0xFFC0_0000) == 0xA980_0000 {
                    let rt2 = (insn >> 10) & 0x1F;
                    // Last register pair of the collector's root snapshot.
                    if rd == X25 && rt2 == LR {
                        self.collections += 1;
                    }
                    let imm7 = (((insn >> 15) & 0x7F) as i32) << 25 >> 25;
                    let addr = (self.read_x_sp(rn) as i64 + i64::from(imm7) * 8) as u64;
                    self.write_u64(addr, self.read_x(rd));
                    self.write_u64(addr + 8, self.read_x(rt2));
                    self.write_x_sp(rn, addr);
                    self.pc = next_pc;
                    continue;
                }
                // LDP post-index (64-bit)
                if (insn & 0xFFC0_0000) == 0xA8C0_0000 {
                    let rt2 = (insn >> 10) & 0x1F;
                    let imm7 = (((insn >> 15) & 0x7F) as i32) << 25 >> 25;
                    let addr = self.read_x_sp(rn);
                    let v1 = self.read_u64(addr);
                    let v2 = self.read_u64(addr + 8);
                    self.write_x(rd, v1);
                    self.write_x(rt2, v2);
                    let new_rn = (addr as i64 + i64::from(imm7) * 8) as u64;
                    self.write_x_sp(rn, new_rn);
                    self.pc = next_pc;
                    continue;
                }

                return Err(format!(
                    "unimplemented AArch64 instruction {insn:#010x} at pc {:#x}",
                    self.pc
                ));
            }
            Err("AArch64 emulator exceeded step budget".into())
        }
    }

    #[test]
    fn cycle_acceleration() {
        use crate::backend::x86_64::tests::{optimized_parity, rotated_loops};
        for (ir, want) in [
            (optimized_parity(1), "266\n"),
            (rotated_loops(1), "0.75 2.203125 61701 21\n"),
        ] {
            assert_eq!(run_emulated(&ir, 100_000).0, want);
        }
    }

    #[test]
    fn optimized_parity_loop() {
        let ir = crate::backend::x86_64::tests::optimized_parity(2);
        assert_eq!(run_emulated(&ir, 100_000).0, "266\n");
        let compiled = compile_aarch64(&ir, Aarch64Os::Linux).unwrap();
        assert!(compiled.code.windows(8).step_by(4).any(|w| {
            let tst = u32::from_le_bytes(w[..4].try_into().unwrap());
            let csel = u32::from_le_bytes(w[4..].try_into().unwrap());
            tst & 0xFFFF_FC1F == 0xF240_001F && csel & 0xFFE0_FC00 == 0x9A80_0000
        }));
        let f = ir.functions.iter().find(|f| f.name == "runParity").unwrap();
        let f = crate::backend::x86_64::schedule_selects(f);
        let (constants, uses) = constants_and_uses(&f);
        assert_eq!(
            allocate(&f, &constants, &uses).bytes,
            0,
            "{}",
            crate::ir::format_ir(&ir)
        );
    }

    #[test]
    fn decimal_loop() {
        let ir = source(crate::backend::x86_64::tests::DECIMAL_LOOP);
        assert_eq!(run_emulated(&ir, 100_000).0, "17.875\n");
        let f = ir
            .functions
            .iter()
            .find(|f| f.name == "decimalLoop")
            .unwrap();
        let (constants, uses) = constants_and_uses(f);
        assert_eq!(allocate(f, &constants, &uses).bytes, 0);
    }

    #[test]
    fn integer_print_fuses_only_single_use_strings() {
        use crate::backend::x86_64::tests::{integer_lines, print_42};
        for ((ir, expected), writes, allocates) in [
            (integer_lines(), 5, false),
            ((print_42(false), b"42\n"), 1, false),
            ((print_42(true), b"42\n42\n"), 4, true),
        ] {
            for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
                let c = compile_aarch64(&ir, os).unwrap();
                let mut emu = match os {
                    Aarch64Os::Linux => {
                        Aarch64Emu::load_elf(&emit_elf64_aarch64(&c, None)).unwrap()
                    }
                    Aarch64Os::MacOs => {
                        Aarch64Emu::load_macho(&emit_macho_arm64(&c, Some(b"proof")))
                    }
                };
                assert_eq!(emu.run(100_000).unwrap(), 0);
                assert_eq!(emu.stdout, expected);
                assert_eq!(emu.writes, writes);
                assert_eq!(emu.mapped_bytes > 0, allocates);
            }
        }
    }

    #[test]
    fn mapped_lists_are_traced_and_collected() {
        let ir = crate::backend::x86_64::tests::mapped_lists(16);
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let c = compile_aarch64(&ir, os).unwrap();
            let mut emu = match os {
                Aarch64Os::Linux => Aarch64Emu::load_elf(&emit_elf64_aarch64(&c, None)).unwrap(),
                Aarch64Os::MacOs => Aarch64Emu::load_macho(&emit_macho_arm64(&c, None)),
            };
            assert_eq!(emu.run(4_000_000).unwrap(), 0);
            assert_eq!(emu.stdout, b"kept=42 32768\n");
            // Seventeen lists each release three buffers on growth. GC must release more.
            assert!(emu.collections > 0);
            assert!(emu.unmapped.len() > 17 * 3);
            assert!(emu.unmapped.iter().all(|&size| size == PAGE_BYTES));
        }
    }

    #[test]
    fn aligned_neon_sums() {
        let mut asm = Aarch64Asm::new();
        emit_list_sum(&mut asm, 0, None);
        let (code, _, _) = asm.resolve().unwrap();
        let words: Vec<_> = code
            .chunks_exact(4)
            .map(|w| u32::from_le_bytes(w.try_into().unwrap()))
            .collect();
        let start = words.iter().position(|&w| w == 0xad41_1c46).unwrap();
        assert_eq!(start % 4, 0);
        assert_eq!(words[start + 1], 0xacc2_1444);
        assert_eq!(&words[start + 6..start + 8], &[0xf100_2063, 0x54ff_ff21]);
    }

    #[test]
    fn bulk_copy_growth_and_mix() {
        use crate::backend::x86_64::tests::{
            growth_cases, large_growth, prefix_growth, rotated_loops,
        };
        for ((ir, expected), unmaps) in [
            (growth_cases(), &[16384][..]),
            (
                large_growth(),
                &[
                    16384, 16384, 16384, 16384, 32768, 65536, 131072, 262144, 524288,
                ],
            ),
            (prefix_growth(), &[16384; 4]),
            ((rotated_loops(2), "0.75 2.203125 61701 21\n".into()), &[]),
        ] {
            for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
                let c = compile_aarch64(&ir, os).unwrap();
                if ir.functions.len() > 1 {
                    for f in ir
                        .functions
                        .iter()
                        .filter(|f| matches!(f.name.as_str(), "mix" | "branchy" | "light"))
                    {
                        let f = super::super::x86_64::schedule_selects(f);
                        let (constants, uses) = constants_and_uses(&f);
                        assert_eq!(allocate(&f, &constants, &uses).bytes, 0, "{}", f.name);
                    }
                    let words: Vec<_> = c
                        .code
                        .chunks_exact(4)
                        .map(|w| u32::from_le_bytes(w.try_into().unwrap()))
                        .collect();
                    let mut found = [false; 3];
                    for (i, &w) in words.iter().enumerate() {
                        if w & 0xff80_001f != 0x5480_000b {
                            continue;
                        }
                        let start = (i as i32 + ((w as i32) << 8 >> 13)) as usize;
                        let body = &words[start..i];
                        let float = body.iter().any(|w| w & 0xffe0_0c00 == 0x1e60_0c00);
                        let heavy = body.iter().any(|w| w & 0xffe0_fc00 == 0x1e60_0800);
                        if !float && !heavy && !body.iter().any(|w| w & 0xffe0_0c00 == 0x9a80_0000)
                        {
                            continue;
                        }
                        found[if heavy { 2 } else { usize::from(float) }] = true;
                        assert_eq!(start % 4, 0);
                        assert!(
                            body.iter()
                                .all(|w| !matches!(w & 0xff80_0000, 0xd280_0000 | 0xf280_0000)),
                            "{body:08x?}"
                        );
                        if heavy {
                            assert!(!float);
                            assert!(body.windows(2).any(|w| w[0] & 0xffe0_fc1f == 0x1e60_2000
                                && w[1] & 0xff00_0000 == 0x5400_0000));
                        }
                        assert_ne!(words[i + 1] & 0xfc00_0000, 0x1400_0000, "{body:08x?}");
                        assert_eq!(body.last().unwrap() & 0xffe0_fc1f, 0xeb00_001f);
                        assert!(body.iter().all(|w| !matches!(
                            w & 0xffff_fc00,
                            0x1e60_4000 | 0x9e66_0000 | 0x9e67_0000
                        )));
                    }
                    assert_eq!(found, [true; 3]);
                }
                let mut emu = match os {
                    Aarch64Os::Linux => {
                        Aarch64Emu::load_elf(&emit_elf64_aarch64(&c, None)).unwrap()
                    }
                    Aarch64Os::MacOs => Aarch64Emu::load_macho(&emit_macho_arm64(&c, None)),
                };
                assert_eq!(emu.run(6_000_000).unwrap(), 0);
                assert_eq!(emu.stdout, expected.as_bytes());
                assert_eq!(emu.unmapped, unmaps);
            }
        }
    }

    #[test]
    fn numeric_elf_and_macho() {
        use crate::backend::x86_64::tests::{bitcast_round_trips, numeric_cases, parity_loop};
        let (ir, expected) = numeric_cases();
        let f = super::super::x86_64::schedule_selects(ir.func(ir.entry.unwrap()));
        let (constants, uses) = constants_and_uses(&f);
        let homes = allocate(&f, &constants, &uses).values;
        assert!(bitcast_round_trips(&f).any(|indices| {
            matches!(
                indices.map(|i| homes[i]),
                [Home::Reg(_), Home::FReg(_), Home::Reg(_)]
            )
        }));
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            for (p, want, parity) in [
                (&ir, expected.as_str(), false),
                (&parity_loop(), "-4\n", true),
            ] {
                let c = compile_aarch64(p, os).unwrap();
                let words: Vec<_> = c
                    .code
                    .chunks_exact(4)
                    .map(|w| u32::from_le_bytes(w.try_into().unwrap()))
                    .collect();
                if parity {
                    let f = &crate::backend::x86_64::schedule_selects(
                        &p.functions[p.entry.unwrap().0 as usize],
                    );
                    let (constants, uses) = constants_and_uses(f);
                    assert_eq!(allocate(f, &constants, &uses).bytes, 0);
                    assert!(
                        words.windows(2).any(|w| w[0] & 0xFFFF_FC1F == 0xF240_001F
                            && w[1] & 0xFFE0_FC00 == 0x9A80_0000)
                    );
                } else {
                    for op in [
                        0x4EE4_8400,
                        0x1E64_2800,
                        0x1E61_2800,
                        0x1E61_0800,
                        0x1E61_2000,
                        0x9E78_0009,
                    ] {
                        assert!(words.contains(&op), "{op:x}");
                    }
                }
                let mut emu = match os {
                    Aarch64Os::Linux => {
                        Aarch64Emu::load_elf(&emit_elf64_aarch64(&c, None)).unwrap()
                    }
                    Aarch64Os::MacOs => Aarch64Emu::load_macho(&emit_macho_arm64(&c, None)),
                };
                assert_eq!(emu.run(2_000_000).unwrap(), 0);
                assert_eq!(String::from_utf8(emu.stdout).unwrap(), want);
            }
        }
    }

    #[test]
    fn modular_and_stack_float_on_both_targets() {
        use crate::backend::x86_64::tests::{FLOAT_VALUES, float_lines, modular_cases};
        let (ir, expected) = modular_cases();
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let run = |ir: &IrProgram, heap: bool| {
                let h = RuntimeNeeds::used_by(ir, NativeTarget::Aarch64).unwrap();
                assert_eq!(h.alloc, heap);
                assert_eq!(h.float_string, heap);
                let c = compile_aarch64(ir, os).unwrap();
                let (mut emu, len) = match os {
                    Aarch64Os::Linux => {
                        let b = emit_elf64_aarch64(&c, None);
                        (Aarch64Emu::load_elf(&b).unwrap(), b.len())
                    }
                    Aarch64Os::MacOs => {
                        let b = emit_macho_arm64(&c, None);
                        (Aarch64Emu::load_macho(&b), b.len())
                    }
                };
                assert_eq!(emu.run(40_000_000).unwrap(), 0);
                if !heap {
                    assert_eq!(emu.mapped_bytes, 0);
                }
                (emu.stdout, len)
            };
            let (out, size) = run(&float_lines(&[44113775.723905], true), false);
            eprintln!("single float {os:?} {size} bytes");
            assert_eq!(out, b"44113775.723905\n");
            assert_eq!(
                run(&float_lines(FLOAT_VALUES, true), false).0,
                run(&float_lines(FLOAT_VALUES, false), true).0
            );
            assert_eq!(String::from_utf8(run(&ir, false).0).unwrap(), expected);
        }
    }
    fn run_emulated(ir: &IrProgram, max_steps: usize) -> (String, u64) {
        let compiled = compile_aarch64(ir, Aarch64Os::Linux).unwrap();
        let elf = emit_elf64_aarch64(&compiled, Some(b"arm64-test-proof"));
        assert_eq!(
            read_embedded_proof_certificate(&elf),
            Some(b"arm64-test-proof".to_vec())
        );
        let mut emu = Aarch64Emu::load_elf(&elf).unwrap();
        let exit = emu.run(max_steps).unwrap();
        assert_eq!(exit, 0);
        let heap_used = emu.mapped_bytes;
        (String::from_utf8(emu.stdout).unwrap(), heap_used)
    }

    #[test]
    fn aarch64_emulates_formal_verification_example_bit_exact() {
        let ir = example();
        let (stdout, _) = run_emulated(&ir, 5_000_000);
        assert_eq!(stdout, EXPECTED);
    }

    #[test]
    fn aarch64_emulates_runtime_cases_records_lists_caps_effects() {
        let ir = runtime_cases();
        let (stdout, _) = run_emulated(&ir, 5_000_000);
        assert_eq!(stdout, RUNTIME_OUTPUT);
    }

    const LOOP_FUNCTIONS: &str = r#"
pure function spin(n: Integer) returns Integer {
    mutable a = 1
    mutable b = 2
    mutable c = 3
    mutable i = 0
    while i < n {
        set a to a + b * 3 - c
        set b to b + a - i
        set c to c + 1
        set i to i + 1
    }
    return a + b + c
}

pure function sumMod(n: Integer) returns Integer {
    mutable acc = 0
    mutable i = 0
    while i < n {
        set acc to acc + (i % 7) + (i / 100)
        set i to i + 1
    }
    return acc
}

"#;
    #[test]
    fn aarch64_emulates_fib_loops_arena_and_stdlib() {
        let ir = source(
            &(LOOP_FUNCTIONS.to_owned()
                + r#"
record Pair {
    x: Integer
    y: Integer
}

pure function allocTemp(i: Integer) returns Integer {
    let p = Pair { x: i, y: i * 2 }
    return p.x + p.y
}

pure function fib(n: Integer) returns Integer {
    if n <= 1 {
        return n
    }
    return fib(n - 1) + fib(n - 2)
}

function main() {
    mutable total = 0
    mutable k = 0
    while k < 10000 {
        set total to total + allocTemp(k)
        set k to k + 1
    }
    let t1 = clockMs()
    writeFile("/tmp/arm64_demo.txt", "arm64-ok")
    let content = readFile("/tmp/arm64_demo.txt")
    let t2 = clockMs()
    print("{total}|{fib(20)}|{spin(1000)}|{sumMod(1000)}|{content}|{t2 >= t1}")
}
"#),
        );
        let (stdout, heap_used) = run_emulated(&ir, 20_000_000);
        // sum_{k=0}^{9999} 3*k = 149985000, fib(20) = 6765
        assert!(
            stdout.starts_with("149985000|6765|") && stdout.ends_with("|arm64-ok|true\n"),
            "unexpected aarch64 stdout: {stdout}"
        );
        // 10,000 temp Pair allocations reclaimed in O(1) must keep peak heap well under 256 KiB.
        assert!(
            heap_used <= 256 * 1024,
            "AArch64 arena was not reclaimed: peak heap {heap_used} bytes"
        );
    }

    #[test]
    fn aarch64_elf64_and_macos_macho_headers_and_proof_roundtrip() {
        let ir = example();
        let proof = b"clarity-arm64-blake3-cert-v1";

        // 1. Linux AArch64 ELF64
        let linux_compiled = compile_aarch64(&ir, Aarch64Os::Linux).unwrap();
        let elf = emit_elf64_aarch64(&linux_compiled, Some(proof));
        assert_eq!(read_embedded_proof_certificate(&elf), Some(proof.to_vec()));
        let plain_elf = emit_elf64_aarch64(&linux_compiled, None);
        assert_eq!(read_embedded_proof_certificate(&plain_elf), None);

        // 2. macOS Apple Silicon ARM64 Mach-O
        let mac_compiled = compile_aarch64(&ir, Aarch64Os::MacOs).unwrap();
        let macho = emit_macho_arm64(&mac_compiled, Some(proof));
        assert_eq!(read_macho_proof_certificate(&macho), Some(proof.to_vec()));
        let plain_macho = emit_macho_arm64(&mac_compiled, None);
        assert_eq!(read_macho_proof_certificate(&plain_macho), None);
        for image in [&plain_macho, &macho] {
            assert_eq!(image.len(), 16_628);
            let sig_cmd = 32 + read_u32_le(image, 20).unwrap() as usize - 16;
            assert_eq!(read_u32_le(image, sig_cmd), Some(LC_CODE_SIGNATURE));
            assert_eq!(read_u32_le(image, sig_cmd + 8), Some(MACHO_PAGE as u32));
            let directory = &image[MACHO_PAGE + 20..];
            assert_eq!(&directory[28..32], &4u32.to_be_bytes());
            for (page, hash) in image[..MACHO_PAGE]
                .chunks_exact(4096)
                .zip(directory[96..].chunks_exact(32))
            {
                assert_eq!(hash, sha256(page));
            }
        }
        // Truncation safety fuzzing across every prefix length
        for len in 0..macho.len() {
            let _ = read_macho_proof_certificate(&macho[..len]);
        }

        // 3. External OS binary tool inspection (/usr/bin/readelf and /usr/bin/file)
        let tmp = std::env::temp_dir().join(format!("clarity_arm64_test_{}", std::process::id()));
        let _ = fs::create_dir_all(&tmp);
        let elf_path = tmp.join("demo_linux_arm64");
        let macho_path = tmp.join("demo_macos_arm64");
        fs::write(&elf_path, &elf).unwrap();
        fs::write(&macho_path, &macho).unwrap();

        if std::path::Path::new("/usr/bin/readelf").exists() {
            let out = Command::new("/usr/bin/readelf")
                .args(["-h", "-l"])
                .arg(&elf_path)
                .output()
                .unwrap();
            assert!(out.status.success());
            let txt = String::from_utf8_lossy(&out.stdout);
            assert!(
                txt.contains("AArch64") && txt.contains("NOTE"),
                "unexpected readelf output:\n{txt}"
            );
        }
        if std::path::Path::new("/usr/bin/file").exists() {
            let out_elf = Command::new("/usr/bin/file")
                .arg(&elf_path)
                .output()
                .unwrap();
            assert!(out_elf.status.success());
            let txt_elf = String::from_utf8_lossy(&out_elf.stdout);
            assert!(
                txt_elf.contains("ELF 64-bit LSB executable") && txt_elf.contains("ARM aarch64"),
                "unexpected file(1) ELF output: {txt_elf}"
            );

            let out_macho = Command::new("/usr/bin/file")
                .arg(&macho_path)
                .output()
                .unwrap();
            assert!(out_macho.status.success());
            let txt_macho = String::from_utf8_lossy(&out_macho.stdout);
            assert!(
                txt_macho.contains("Mach-O 64-bit arm64 executable"),
                "unexpected file(1) Mach-O output: {txt_macho}"
            );
        }
        let _ = fs::remove_dir_all(&tmp);
    }

    const PROOF: &[u8] = b"dynamic-arm64-proof";

    fn u16_at(image: &[u8], at: usize) -> usize {
        u16::from_le_bytes(image[at..at + 2].try_into().unwrap()).into()
    }
    fn u32_at(image: &[u8], at: usize) -> usize {
        read_u32_le(image, at).unwrap() as usize
    }
    fn u64_at(image: &[u8], at: usize) -> usize {
        read_u64_le(image, at).unwrap() as usize
    }
    fn cstr_at(image: &[u8], at: usize) -> String {
        let len = image[at..].iter().position(|&b| b == 0).unwrap();
        String::from_utf8(image[at..at + len].to_vec()).unwrap()
    }

    /// (type, flags, offset, vaddr, size, align) of every ELF program header.
    fn elf_segments(image: &[u8]) -> Vec<(u32, usize, usize, usize, usize, usize)> {
        (0..u16_at(image, 56))
            .map(|i| {
                let p = 64 + 56 * i;
                assert_eq!(u64_at(image, p + 32), u64_at(image, p + 40));
                (
                    u32_at(image, p) as u32,
                    u32_at(image, p + 4),
                    u64_at(image, p + 8),
                    u64_at(image, p + 16),
                    u64_at(image, p + 32),
                    u64_at(image, p + 48),
                )
            })
            .collect()
    }

    /// Read DT_NEEDED and the GLOB_DAT relocations as a dynamic loader would.
    fn elf_imports(image: &[u8]) -> (Vec<String>, Vec<(u64, String)>) {
        let file = |vaddr: usize| vaddr - ELF_BASE as usize;
        let dynamic = elf_segments(image)
            .into_iter()
            .find(|s| s.0 == PT_DYNAMIC)
            .unwrap();
        let entries: Vec<(usize, usize)> = (dynamic.2..dynamic.2 + dynamic.4)
            .step_by(16)
            .map(|at| (u64_at(image, at), u64_at(image, at + 8)))
            .collect();
        assert_eq!(entries.last(), Some(&(0, 0)));
        let tag = |t| entries.iter().find(|e| e.0 == t).unwrap().1;
        assert_eq!(tag(30), 8, "DF_BIND_NOW");
        assert_eq!((tag(9), tag(11)), (24, 24));
        let (strtab, symtab, rela) = (file(tag(5)), file(tag(6)), file(tag(7)));
        let count = tag(8) / 24;
        let hash = file(tag(4));
        assert_eq!(u32_at(image, hash), 1);
        assert_eq!(u32_at(image, hash + 4), count + 1);
        let needed = entries
            .iter()
            .filter(|e| e.0 == 1)
            .map(|e| cstr_at(image, strtab + e.1))
            .collect();
        let slots = (0..count)
            .map(|i| {
                let at = rela + i * 24;
                let info = u64_at(image, at + 8);
                assert_eq!(info & 0xffff_ffff, 1025, "R_AARCH64_GLOB_DAT");
                let symbol = symtab + (info >> 32) * 24;
                assert_eq!(&image[symbol + 4..symbol + 8], &[0x12, 0, 0, 0]);
                (
                    u64_at(image, at) as u64,
                    cstr_at(image, strtab + u32_at(image, symbol)),
                )
            })
            .collect();
        (needed, slots)
    }

    fn macho_commands(image: &[u8]) -> Vec<(u32, usize)> {
        let mut at = 32;
        let commands = (0..u32_at(image, 16))
            .map(|_| {
                let start = at;
                at += u32_at(image, start + 4);
                (u32_at(image, start) as u32, start)
            })
            .collect();
        assert_eq!(at, 32 + u32_at(image, 20));
        commands
    }

    /// Interpret the bind opcodes as dyld would: (dylib, symbol, unslid slot address).
    fn macho_binds(image: &[u8]) -> Vec<(String, String, u64)> {
        let commands = macho_commands(image);
        let find = |cmd| commands.iter().filter(move |c| c.0 == cmd).map(|c| c.1);
        let segments: Vec<usize> = find(LC_SEGMENT_64).collect();
        let dylibs: Vec<String> = find(LC_LOAD_DYLIB)
            .map(|at| cstr_at(image, at + u32_at(image, at + 8)))
            .collect();
        let info = find(LC_DYLD_INFO_ONLY).next().unwrap();
        let mut at = u32_at(image, info + 16);
        let end = at + u32_at(image, info + 20);
        let uleb = |at: &mut usize| {
            let (mut value, mut shift) = (0usize, 0);
            loop {
                let byte = image[*at];
                *at += 1;
                value |= usize::from(byte & 0x7f) << shift;
                shift += 7;
                if byte < 0x80 {
                    return value;
                }
            }
        };
        let (mut ordinal, mut symbol, mut slot) = (0, String::new(), 0);
        let mut binds = Vec::new();
        while at < end {
            let (opcode, imm) = (image[at] & 0xf0, usize::from(image[at] & 0x0f));
            at += 1;
            match opcode {
                0x00 => return binds,
                0x10 => ordinal = imm,
                0x20 => ordinal = uleb(&mut at),
                0x40 => {
                    symbol = cstr_at(image, at);
                    at += symbol.len() + 1;
                }
                0x50 => assert_eq!(imm, 1),
                0x70 => {
                    let segment = segments[imm];
                    assert!(cstr16_eq(&image[segment + 8..segment + 24], b"__DATA"));
                    slot = u64_at(image, segment + 24) + uleb(&mut at);
                }
                0x90 => binds.push((dylibs[ordinal - 1].clone(), symbol.clone(), slot as u64)),
                other => panic!("unexpected bind opcode {other:#x}"),
            }
        }
        panic!("bind opcodes are not terminated")
    }

    fn check_code_signature(image: &[u8]) {
        let (_, at) = macho_commands(image).pop().unwrap();
        assert_eq!(u32_at(image, at) as u32, LC_CODE_SIGNATURE);
        let (offset, size) = (u32_at(image, at + 8), u32_at(image, at + 12));
        assert_eq!((offset % 16, offset + size), (0, image.len()));
        let be = |at: usize| u32::from_be_bytes(image[at..at + 4].try_into().unwrap()) as usize;
        assert_eq!((be(offset), be(offset + 4)), (0xFADE_0CC0, size));
        let directory = offset + 20;
        assert_eq!(be(directory), 0xFADE_0C02);
        assert_eq!(be(directory + 8), 0x20400);
        assert_eq!(be(directory + 12), 0x20002);
        assert_eq!(be(directory + 32), offset, "codeLimit");
        let slots = be(directory + 28);
        assert_eq!(slots, offset.div_ceil(4096));
        let hashes = directory + be(directory + 16);
        for (i, page) in image[..offset].chunks(4096).enumerate() {
            assert_eq!(image[hashes + i * 32..][..32], sha256(page), "page {i}");
        }
        assert_eq!(hashes + slots * 32, image.len());
    }

    const FFI: &str = r#"
from c "libc.so.6" {
    function labs(x: Integer) returns Integer
    function strlen(s: Text) returns Integer
}
from c "libm.so.6" {
    function sqrt(x: Float) returns Float
}
from c "/opt/clarity/libdemo.dylib" {
    function greet(name: Text) returns Text
    function missing() returns Text
    function flag(on: Integer) returns Boolean
    function mix(a: Integer, b: Float, c: Integer, d: Float, e: Integer, f: Float, g: Integer, h: Float, i: Integer, j: Float, k: Integer, l: Float, m: Integer, n: Float, o: Integer, p: Float, q: Integer, r: Float, s: Text, t: Integer)
}

function main() {
    mutable total = 0
    mutable x = 0.5
    mutable i = 0
    while i < 3 {
        set total to total + labs(0 - i) + strlen("abc{i}")
        set x to x + sqrt(4.0)
        set i to i + 1
    }
    print(total)
    print(x)
    print("[{greet("arm")}][{greet("")}][{missing()}]")
    print("{flag(1)} {flag(0)}")
    mix(1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 5.5, 6, 6.5, 7, 7.5, 8, 8.5, 9, 9.5, "tail", 10)
}
"#;
    const FFI_SYMBOLS: [&str; 7] = ["labs", "strlen", "sqrt", "greet", "missing", "flag", "mix"];

    #[test]
    fn dynamic_elf64_structure() {
        let compiled = compile_aarch64(&source(FFI), Aarch64Os::Linux).unwrap();
        let plain = emit_elf64_aarch64(&compiled, None);
        assert_eq!(read_embedded_proof_certificate(&plain), None);
        assert_eq!(elf_segments(&plain).len(), 5);

        let image = emit_elf64_aarch64(&compiled, Some(PROOF));
        assert_eq!(
            read_embedded_proof_certificate(&image).as_deref(),
            Some(PROOF)
        );
        let segments = elf_segments(&image);
        let kinds: Vec<u32> = segments.iter().map(|s| s.0).collect();
        assert_eq!(
            kinds,
            [PT_PHDR, PT_INTERP, PT_LOAD, PT_LOAD, PT_DYNAMIC, PT_NOTE]
        );
        assert_eq!((segments[0].2, segments[0].4), (64, 6 * 56));
        let interp = segments[1];
        assert_eq!(
            &image[interp.2..interp.2 + interp.4],
            b"/lib/ld-linux-aarch64.so.1\0"
        );
        for load in &segments[2..4] {
            assert_eq!(load.5, 0x1_0000);
            assert_eq!((load.2 % 0x1_0000, load.3 % 0x1_0000), (0, 0));
        }
        assert_eq!((segments[2].1, segments[3].1), (5, 6));
        assert_eq!(segments[3].2 + segments[3].4, image.len());

        let (needed, slots) = elf_imports(&image);
        assert_eq!(
            needed,
            ["libc.so.6", "libm.so.6", "/opt/clarity/libdemo.dylib"]
        );
        let got = segments[4].3 + segments[4].4;
        for (i, (slot, symbol)) in slots.iter().enumerate() {
            assert_eq!(*slot, (got + i * 8) as u64);
            assert_eq!(symbol, FFI_SYMBOLS[i]);
        }
        assert_eq!(slots.len(), FFI_SYMBOLS.len());
    }

    #[test]
    fn dynamic_macho_structure() {
        let compiled = compile_aarch64(&source(FFI), Aarch64Os::MacOs).unwrap();
        for proof in [None, Some(PROOF)] {
            let image = emit_macho_arm64(&compiled, proof);
            assert_eq!(read_macho_proof_certificate(&image).as_deref(), proof);
            check_code_signature(&image);

            let commands = macho_commands(&image);
            let segments: Vec<usize> = commands
                .iter()
                .filter(|c| c.0 == LC_SEGMENT_64)
                .map(|c| c.1)
                .collect();
            let names: Vec<String> = segments.iter().map(|&at| cstr_at(&image, at + 8)).collect();
            assert_eq!(names, ["__PAGEZERO", "__TEXT", "__DATA", "__LINKEDIT"]);
            // Segments must be contiguous in the file and in memory.
            for pair in segments[1..].windows(2) {
                let [a, b] = [pair[0], pair[1]];
                assert_eq!(
                    u64_at(&image, a + 24) + u64_at(&image, a + 32),
                    u64_at(&image, b + 24)
                );
                assert_eq!(
                    u64_at(&image, a + 40) + u64_at(&image, a + 48),
                    u64_at(&image, b + 40)
                );
                assert_eq!(u64_at(&image, b + 40) % MACHO_PAGE, 0);
            }
            let data = segments[2];
            assert_eq!(
                (u32_at(&image, data + 56), u32_at(&image, data + 60)),
                (3, 3)
            );
            let got = data + 72;
            assert_eq!(cstr_at(&image, got), "__got");
            assert_eq!(u64_at(&image, got + 32), u64_at(&image, data + 24));
            assert_eq!(u64_at(&image, got + 40), FFI_SYMBOLS.len() * 8);
            assert_eq!(u32_at(&image, got + 64), 6);
            let linkedit = segments[3];
            assert_eq!(
                u64_at(&image, linkedit + 40) + u64_at(&image, linkedit + 48),
                image.len()
            );

            let binds = macho_binds(&image);
            assert_eq!(binds.len(), FFI_SYMBOLS.len());
            for (i, (dylib, symbol, slot)) in binds.iter().enumerate() {
                let library = if i < 3 {
                    "/usr/lib/libSystem.B.dylib"
                } else {
                    "/opt/clarity/libdemo.dylib"
                };
                assert_eq!(dylib, library);
                assert_eq!(*symbol, format!("_{}", FFI_SYMBOLS[i]));
                assert_eq!(*slot as usize, u64_at(&image, got + 32) + i * 8);
            }
        }
    }

    #[test]
    fn macho_bind_opcodes_cover_many_libraries_and_wide_offsets() {
        let mut compiled = compile_aarch64(&source(FFI), Aarch64Os::MacOs).unwrap();
        compiled.c_imports = (0..40)
            .map(|i| CImport {
                library: format!("lib{}.dylib", i / 2),
                symbol: format!("{}f{i}", if i == 7 { "_" } else { "" }),
            })
            .collect();
        let image = emit_macho_arm64(&compiled, Some(PROOF));
        check_code_signature(&image);
        let binds = macho_binds(&image);
        assert_eq!(binds.len(), 40);
        for (i, (dylib, symbol, _)) in binds.iter().enumerate() {
            assert_eq!(*dylib, format!("lib{}.dylib", i / 2));
            assert_eq!(*symbol, format!("_f{i}"));
        }
        assert_eq!(binds[39].2 - binds[0].2, 39 * 8);
    }

    /// Load an image for `os` with its imports bound to the emulator's mock functions.
    fn load_image(ir: &IrProgram, os: Aarch64Os) -> Aarch64Emu {
        let compiled = compile_aarch64(ir, os).unwrap();
        match os {
            Aarch64Os::Linux => {
                let image = emit_elf64_aarch64(&compiled, Some(PROOF));
                assert_eq!(
                    read_embedded_proof_certificate(&image).as_deref(),
                    Some(PROOF)
                );
                let mut emu = Aarch64Emu::load_elf(&image).unwrap();
                if !compiled.c_imports.is_empty() {
                    emu.bind_imports(&elf_imports(&image).1);
                }
                emu
            }
            Aarch64Os::MacOs => {
                let image = emit_macho_arm64(&compiled, Some(PROOF));
                assert_eq!(read_macho_proof_certificate(&image).as_deref(), Some(PROOF));
                check_code_signature(&image);
                let mut emu = Aarch64Emu::load_macho(&image);
                if !compiled.c_imports.is_empty() {
                    let slots: Vec<_> = macho_binds(&image)
                        .into_iter()
                        .map(|(_, symbol, slot)| (slot + 0x80_0000, symbol[1..].to_string()))
                        .collect();
                    emu.bind_imports(&slots);
                }
                emu
            }
        }
    }

    #[test]
    fn c_calls_follow_aapcs64_and_convert_strings() {
        let ir = source(FFI);
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            assert_eq!(emu.run(1_000_000).unwrap(), 0);
            assert_eq!(
                String::from_utf8(emu.stdout).unwrap(),
                "15\n6.5\n[hi arm][hi ][]\ntrue false\n"
            );
            let mix = emu.c_calls.last().unwrap();
            assert_eq!(mix.symbol, "mix");
            assert_eq!(mix.ints, [1, 2, 3, 4, 5, 6, 7, 8]);
            assert_eq!(mix.floats, [1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5]);
            // Overflow arguments keep their declaration order: q, r, s, t.
            assert_eq!(mix.stack[..2], [9, 9.5f64.to_bits()]);
            assert_eq!(mix.stack[3], 10);
        }
    }

    #[test]
    fn live_values_survive_c_calls() {
        let ir = source(
            r#"
from c "libm.so.6" { function sqrt(x: Float) returns Float }
from c "libc.so.6" { function labs(x: Integer) returns Integer }

function blend(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer, h: Integer, i: Integer, p: Float, q: Float) returns Float {
    let r = sqrt(p)
    let s = labs(a)
    let t = sqrt(q)
    print("{a} {b} {c} {d} {e} {f} {g} {h} {i} {s}")
    return r * 100.0 + t + p + q
}
function main() {
    print(blend(-1, 2, 3, 4, 5, 6, 7, 8, 9, 16.0, 9.0))
}
"#,
        );
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            assert_eq!(emu.run(100_000).unwrap(), 0);
            assert_eq!(
                String::from_utf8(emu.stdout).unwrap(),
                "-1 2 3 4 5 6 7 8 9 1\n428\n"
            );
        }
    }

    const C_TYPES: &str = r#"
from c "/opt/clarity/libdemo.dylib" {
    record Point { x: Integer, y: Integer }
    record Vec3 { x: Float, y: Float, z: Float }
    record Rect { x: Float, y: Float, w: Float, h: Float }
    record PairMixed { ok: Boolean, val: Float }
    record Tiny { on: Boolean }
    record Flagged { active: Boolean, id: Integer, label: Text }
    record Nested { origin: Point, tag: Flagged, scale: Float }
    record Wide { a: Boolean, b: Boolean, c: Boolean, d: Boolean, e: Boolean, f: Boolean, g: Boolean, h: Boolean, i: Boolean, j: Boolean, k: Boolean, l: Boolean, m: Boolean, n: Boolean, o: Boolean, p: Boolean, q: Boolean }

    function keep_point(cb: function(Point) returns Point)
    function relay_point(p: Point) returns Point
    function keep_vec3(cb: function(Vec3, Vec3, Vec3, Float) returns Vec3)
    function relay_vec3(a: Vec3, b: Vec3, c: Vec3, k: Float) returns Vec3
    function keep_rect(cb: function(Rect, Float) returns Rect)
    function relay_rect(r: Rect, by: Float) returns Rect
    function keep_mixed(cb: function(PairMixed) returns PairMixed)
    function relay_mixed(m: PairMixed) returns PairMixed
    function keep_flagged(cb: function(Flagged, Integer) returns Flagged)
    function relay_flagged(f: Flagged, bonus: Integer) returns Flagged
    function keep_nested(cb: function(Nested) returns Nested)
    function relay_nested(n: Nested) returns Nested
    function keep_wide(cb: function(Wide) returns Wide)
    function relay_wide(w: Wide) returns Wide
    function keep_text(cb: function(Text) returns Text)
    function relay_text(s: Text) returns Text
    function keep_bools(cb: function(Integer, Integer, Integer, Integer, Integer, Integer, Integer, Point, Boolean, Boolean, Integer, Boolean, Tiny, Boolean, Flagged) returns Boolean)
    function relay_bools(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer, p: Point, h: Boolean, i: Boolean, j: Integer, k: Boolean, t: Tiny, l: Boolean, m: Flagged) returns Boolean
}
from c "libc.so.6" {
    function sort_array() returns Integer
    function read_i64(p: Integer) returns Integer
    function qsort(base: Integer, count: Integer, size: Integer, cmp: function(Integer, Integer) returns Integer)
}
"#;

    #[test]
    fn c_structs_and_callbacks_round_trip() {
        let ir = source(&format!(
            "{C_TYPES}{}",
            r#"
function turn(p: Point) returns Point {
    return Point { x: 0 - p.y, y: p.x }
}
function blend(a: Vec3, b: Vec3, c: Vec3, k: Float) returns Vec3 {
    return Vec3 { x: a.x + b.x + c.x * k, y: a.y + b.y + c.y * k, z: a.z + b.z + c.z * k }
}
function grow(r: Rect, by: Float) returns Rect {
    return Rect { x: r.x - by, y: r.y - by, w: r.w + by, h: r.h + by }
}
function flip(m: PairMixed) returns PairMixed {
    return PairMixed { ok: m.ok == false, val: m.val + 10.5 }
}
function tag(f: Flagged, bonus: Integer) returns Flagged {
    return Flagged { active: f.active == false, id: f.id + bonus, label: "{f.label}:{bonus}" }
}
function nest(n: Nested) returns Nested {
    return Nested { origin: turn(n.origin), tag: tag(n.tag, 1), scale: n.scale * 2.0 }
}
function widen(w: Wide) returns Wide {
    return Wide { a: w.q, b: w.b, c: w.c, d: w.d, e: w.e, f: w.f, g: w.g, h: w.h, i: w.i, j: w.j, k: w.k, l: w.l, m: w.m, n: w.n, o: w.o, p: w.p, q: w.a }
}
function shout(s: Text) returns Text {
    return "{s}!"
}
function many(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer, p: Point, h: Boolean, i: Boolean, j: Integer, k: Boolean, t: Tiny, l: Boolean, m: Flagged) returns Boolean {
    print("{a}{b}{c}{d}{e}{f}{g} {p.x} {p.y} {h} {i} {j} {k} {t.on} {l} {m.active} {m.id} {m.label}")
    return l == false
}
function ascending(a: Integer, b: Integer) returns Integer {
    let x = read_i64(a)
    let y = read_i64(b)
    if x < y { return -1 }
    if x > y { return 1 }
    return 0
}
function main() {
    keep_point(turn)
    let p = relay_point(Point { x: 3, y: 9 })
    print("{p.x} {p.y}")
    keep_vec3(blend)
    let v = relay_vec3(Vec3 { x: 1.0, y: 2.0, z: 3.0 }, Vec3 { x: 4.5, y: 5.5, z: 6.5 }, Vec3 { x: 10.0, y: 20.0, z: 30.0 }, 2.0)
    print("{v.x} {v.y} {v.z}")
    keep_rect(grow)
    let r = relay_rect(Rect { x: 10.0, y: 20.0, w: 30.0, h: 40.0 }, 2.5)
    print("{r.x} {r.y} {r.w} {r.h}")
    keep_mixed(flip)
    let m = relay_mixed(PairMixed { ok: true, val: 2.0 })
    print("{m.ok} {m.val}")
    keep_flagged(tag)
    let f = relay_flagged(Flagged { active: true, id: 7, label: "clarity" }, 35)
    print("{f.active} {f.id} {f.label}")
    keep_nested(nest)
    let n = relay_nested(Nested { origin: Point { x: 1, y: 2 }, tag: f, scale: 1.5 })
    print("{n.origin.x} {n.origin.y} {n.tag.active} {n.tag.id} {n.tag.label} {n.scale}")
    keep_wide(widen)
    let w = relay_wide(Wide { a: true, b: false, c: true, d: false, e: true, f: false, g: true, h: false, i: true, j: false, k: true, l: false, m: true, n: false, o: true, p: false, q: false })
    print("{w.a} {w.b} {w.o} {w.p} {w.q}")
    keep_text(shout)
    print(relay_text("hey"))
    keep_bools(many)
    print(to_text(relay_bools(1, 2, 3, 4, 5, 6, 7, p, true, false, 99, true, Tiny { on: true }, false, f)))
    let items = sort_array()
    qsort(items, 6, 8, ascending)
    print("{read_i64(items)}")
}
"#
        ));
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            assert_eq!(emu.run(5_000_000).unwrap(), 0);
            assert_eq!(
                String::from_utf8(emu.stdout.clone()).unwrap(),
                "-9 3\n25.5 47.5 69.5\n7.5 17.5 32.5 42.5\nfalse 12.5\n\
                 false 42 clarity:35\n-2 1 true 43 clarity:35:1 3\n\
                 false false true false true\nhey!\n\
                 1234567 -9 3 true false 99 true true false false 42 clarity:35\ntrue\n-20\n",
                "{os:?}"
            );
            let sorted: Vec<i64> = (0..6)
                .map(|i| emu.read_u64(0x6300_0000 + i * 8) as i64)
                .collect();
            assert_eq!(sorted, [-20, -7, 3, 19, 42, 100]);

            let call = |name: &str| emu.c_calls.iter().find(|c| c.symbol == name).unwrap();
            assert_eq!(call("relay_point").ints[..2], [3, 9]);
            // The third HFA finds two free registers, spills whole and closes D6 and D7.
            let vec3 = call("relay_vec3");
            assert_eq!(vec3.floats[..6], [1.0, 2.0, 3.0, 4.5, 5.5, 6.5]);
            assert_eq!(
                vec3.stack[..4],
                [10.0f64, 20.0, 30.0, 2.0].map(f64::to_bits)
            );
            assert_eq!(
                call("relay_mixed").ints[..2],
                [1, 2.0f64.to_bits()],
                "a mixed struct travels in X registers"
            );
            let flagged = call("relay_flagged");
            assert_eq!(flagged.ints[1], 35, "a large struct uses one register");
            // Stack positions match Clang for the same C prototype.
            let bools = call("relay_bools");
            assert_eq!(bools.ints[..7], [1, 2, 3, 4, 5, 6, 7]);
            assert_eq!(bools.stack[..2], [-9i64 as u64, 3]);
            let byte = |at: usize| bools.stack[at / 8].to_le_bytes()[at % 8];
            let [h, i, j, k, t, l] = match os {
                Aarch64Os::Linux => [16, 24, 32, 40, 48, 56],
                Aarch64Os::MacOs => [16, 17, 24, 32, 40, 48],
            };
            assert_eq!([h, i, j, k, t, l].map(byte), [1, 0, 99, 1, 1, 0], "{os:?}");
        }
    }

    #[test]
    fn c_int32_values_keep_their_sign() {
        let ir = source(
            r#"
from c "/opt/clarity/libdemo.dylib" {
    record Pair32 { a: Int32, b: Int32 }
    record Triple32 { a: Int32, b: Int32, c: Int32 }
    record Large32 { on: Boolean, a: Int32, p: Pair32, w: Integer, z: Int32 }

    function negate32(x: Int32) returns Int32
    function keep_pair(cb: function(Pair32) returns Pair32)
    function relay_pair(p: Pair32) returns Pair32
    function keep_triple(cb: function(Triple32) returns Triple32)
    function relay_triple(t: Triple32) returns Triple32
    function keep_large(cb: function(Large32) returns Large32)
    function relay_large(l: Large32) returns Large32
    function keep_words(cb: function(Int32, Int32, Int32, Int32, Int32, Int32, Int32, Int32, Int32, Boolean, Int32, Integer) returns Int32)
    function relay_words(a: Int32, b: Int32, c: Int32, d: Int32, e: Int32, f: Int32, g: Int32, h: Int32, i: Int32, on: Boolean, j: Int32, k: Integer) returns Int32
}
function swap(p: Pair32) returns Pair32 {
    return Pair32 { a: p.b - 1, b: p.a }
}
function rotate(t: Triple32) returns Triple32 {
    return Triple32 { a: t.c, b: t.a, c: t.b }
}
function shift(l: Large32) returns Large32 {
    return Large32 { on: l.on == false, a: l.z, p: swap(l.p), w: l.w - 1, z: l.a }
}
function many(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer, h: Integer, i: Integer, on: Boolean, j: Integer, k: Integer) returns Integer {
    print("{a} {b} {h} {i} {on} {j} {k}")
    return a + b + c + d + e + f + g + h + i + j
}
function main() {
    print("{negate32(1)} {negate32(123456)} {negate32(-7)}")
    keep_pair(swap)
    let p = relay_pair(Pair32 { a: -5, b: 9 })
    print("{p.a} {p.b}")
    keep_triple(rotate)
    let t = relay_triple(Triple32 { a: -1, b: 2, c: -2147483648 })
    print("{t.a} {t.b} {t.c}")
    keep_large(shift)
    let l = relay_large(Large32 { on: true, a: -3, p: p, w: -9999999999, z: -4 })
    print("{l.on} {l.a} {l.p.a} {l.p.b} {l.w} {l.z}")
    keep_words(many)
    print(relay_words(-1, -2, 3, 4, 5, 6, 7, -8, -90, true, -100, -9999999999))
}
"#,
        );
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            assert_eq!(emu.run(1_000_000).unwrap(), 0);
            assert_eq!(
                String::from_utf8(emu.stdout.clone()).unwrap(),
                "-1 -123456 7\n8 -5\n-2147483648 -1 2\nfalse -4 -6 8 -10000000000 -3\n\
                 -1 -2 -8 -90 true -100 -9999999999\n-176\n",
                "{os:?}"
            );
            let call = |name: &str| emu.c_calls.iter().find(|c| c.symbol == name).unwrap();
            // Two fields share X0. The third starts X1.
            assert_eq!(call("relay_pair").ints[0], 0x0000_0009_FFFF_FFFB);
            assert_eq!(
                call("relay_triple").ints[..2],
                [0x0000_0002_FFFF_FFFF, 0x8000_0000]
            );
            let words = call("relay_words");
            let at = |at: usize| (words.stack[at / 8] >> (at % 8 * 8)) as u32 as i32;
            let [i, j, k] = match os {
                Aarch64Os::Linux => [0, 16, 24],
                Aarch64Os::MacOs => [0, 8, 16], // the Boolean takes byte 4
            };
            assert_eq!([at(i), at(j)], [-90, -100], "{os:?}");
            assert_eq!(words.stack[k / 8] as i64, -9_999_999_999, "{os:?}");
        }
    }

    #[test]
    fn integer_main_is_the_exit_status() {
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            for (text, status) in [
                ("function main() returns Integer { return 42 }", 42),
                ("function main() returns Integer { return 0 - 1 }", -1),
                ("function main() returns Integer { print(7)\n return 3 }", 3),
                ("function main() { print(7) }", 0),
                ("function main() returns Boolean { return true }", 0),
            ] {
                let mut emu = load_image(&source(text), os);
                assert_eq!(emu.run(10_000).unwrap(), status, "{os:?}: {text}");
            }
        }
    }

    #[test]
    fn c_argument_placement_follows_each_platform() {
        use CAbiType::*;
        use CPlace as P;
        let vec3 = Struct(vec![Float; 3]);
        let point = Struct(vec![Int; 2]);
        let large = Struct(vec![Bool, Int, Str]);
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let (places, stack) = place_c_args(
                os,
                &[
                    point.clone(),
                    large.clone(),
                    Struct(vec![]),
                    vec3.clone(),
                    vec3.clone(),
                    vec3.clone(),
                    Float,
                ],
                None,
            );
            assert_eq!(
                places,
                [
                    P::X { first: 0, words: 2 },
                    P::X { first: 2, words: 1 },
                    P::Ignored,
                    P::D { first: 0, words: 3 },
                    P::D { first: 3, words: 3 },
                    P::Stack {
                        offset: 0,
                        words: 3
                    },
                    P::Stack {
                        offset: 24,
                        words: 1
                    },
                ]
            );
            assert_eq!(stack, 32);
            // A pair that needs X7 and X8 spills, and X7 stays unused.
            let mut spill = vec![Int; 7];
            spill.extend([point.clone(), Int, Bool, Bool, Float]);
            let (places, stack) = place_c_args(os, &spill, None);
            assert_eq!(
                places[7..9],
                [
                    P::Stack {
                        offset: 0,
                        words: 2
                    },
                    P::Stack {
                        offset: 16,
                        words: 1
                    }
                ]
            );
            assert_eq!(places[11], P::D { first: 0, words: 1 });
            match os {
                Aarch64Os::Linux => assert_eq!(stack, 40),
                Aarch64Os::MacOs => assert_eq!(
                    (&places[9..11], stack),
                    (
                        &[P::StackByte { offset: 24 }, P::StackByte { offset: 25 }][..],
                        26
                    )
                ),
            }
        }
    }

    #[test]
    fn variadic_placement_follows_each_platform() {
        use CAbiType::*;
        use CPlace as P;
        let x = |first| P::X { first, words: 1 };
        let at = |offset, words| P::Stack { offset, words };

        // snprintf(buf, cap, fmt, ...)
        let snprintf = [Ptr, Int, Str, Str, Int, Float];
        assert_eq!(
            place_c_args(Aarch64Os::MacOs, &snprintf, Some(3)),
            (vec![x(0), x(1), x(2), at(0, 1), at(8, 1), at(16, 1)], 24)
        );
        let registers = vec![x(0), x(1), x(2), x(3), x(4), P::D { first: 0, words: 1 }];
        assert_eq!(
            place_c_args(Aarch64Os::Linux, &snprintf, Some(3)),
            (registers.clone(), 0)
        );
        // The same arguments to a fixed prototype use registers on both systems.
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            assert_eq!(place_c_args(os, &snprintf, None), (registers.clone(), 0));
        }

        // Offsets from Clang 22 for `int v(long, ...)`: HFAs and small structs go by value,
        // a struct over 16 bytes by pointer, and an empty struct takes no slot.
        let aggregates = [
            Int,
            Struct(vec![Float; 2]),
            Int,
            Struct(vec![Float; 4]),
            Struct(vec![Int; 2]),
            Struct(vec![Int; 3]),
            Struct(vec![]),
            Struct(vec![Int, Bool]),
            Float,
        ];
        assert_eq!(
            place_c_args(Aarch64Os::MacOs, &aggregates, Some(1)),
            (
                vec![
                    x(0),
                    at(0, 2),
                    at(16, 1),
                    at(24, 4),
                    at(56, 2),
                    at(72, 1),
                    P::Ignored,
                    at(80, 2),
                    at(96, 1),
                ],
                104
            )
        );
        assert_eq!(
            place_c_args(Aarch64Os::Linux, &aggregates, Some(1)),
            (
                vec![
                    x(0),
                    P::D { first: 0, words: 2 },
                    x(1),
                    P::D { first: 2, words: 4 },
                    P::X { first: 2, words: 2 },
                    x(4),
                    P::Ignored,
                    P::X { first: 5, words: 2 },
                    P::D { first: 6, words: 1 },
                ],
                0
            )
        );

        // A fixed `_Bool` that spills stays packed; the variadic area realigns after it.
        let mut spill = vec![Int; 8];
        spill.extend([Bool, Int]);
        let (places, stack) = place_c_args(Aarch64Os::MacOs, &spill, Some(9));
        assert_eq!(
            (&places[8..], stack),
            (&[P::StackByte { offset: 0 }, at(8, 1)][..], 16)
        );
    }

    #[test]
    fn variadic_calls_pass_arguments_where_c_reads_them() {
        let ir = source(
            r#"
from c "libc.so.6" {
    record Pair { a: Integer, b: Integer }
    record Vec2 { x: Float, y: Float }
    record Big { a: Integer, b: Integer, c: Integer }
    function scratch() returns Integer
    function snprintf(buf: Integer, cap: Integer, fmt: Text, ...) returns Integer
    function vmix(first: Integer, ...) returns Integer
    function vspill(a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer, h: Integer, on: Boolean, ...) returns Integer
}
function main() {
    let buf = scratch()
    let n = snprintf(buf, 64, "%s %lld %.2f", "total", -42, 3.14159)
    print("{n}:{c_read_cstr(buf)}")
    let many = snprintf(buf, 64, "%lld%lld%lld%lld%lld%lld%s", 1, 2, 3, 4, 5, 6, "tail")
    print("{many}:{c_read_cstr(buf)}")
    vmix(1, Vec2 { x: 1.5, y: 2.5 }, Pair { a: 7, b: 8 }, Big { a: 10, b: 20, c: 30 }, true, 9.5)
    vspill(1, 2, 3, 4, 5, 6, 7, 8, true, 99)
}
"#,
        );
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            assert_eq!(emu.run(1_000_000).unwrap(), 0);
            assert_eq!(
                String::from_utf8(emu.stdout.clone()).unwrap(),
                "14:total -42 3.14\n10:123456tail\n",
                "{os:?}"
            );
            let call = |name: &str| emu.c_calls.iter().find(|c| c.symbol == name).unwrap();

            let snprintf = call("snprintf");
            assert_eq!(snprintf.ints[..2], [SCRATCH, 64]);
            let (label, number, float) = match os {
                Aarch64Os::MacOs => (snprintf.stack[0], snprintf.stack[1], snprintf.stack[2]),
                Aarch64Os::Linux => (
                    snprintf.ints[3],
                    snprintf.ints[4],
                    snprintf.floats[0].to_bits(),
                ),
            };
            assert_eq!(emu.read_cstr(label), "total");
            assert_eq!((number as i64, f64::from_bits(float)), (-42, 3.14159));

            let vmix = call("vmix");
            let [x, y, a, b, _, on, last] = match os {
                Aarch64Os::MacOs => vmix.stack[..7].try_into().unwrap(),
                Aarch64Os::Linux => [
                    vmix.floats[0].to_bits(),
                    vmix.floats[1].to_bits(),
                    vmix.ints[1],
                    vmix.ints[2],
                    vmix.ints[3],
                    vmix.ints[4],
                    vmix.floats[2].to_bits(),
                ],
            };
            assert_eq!([x, y, last].map(f64::from_bits), [1.5, 2.5, 9.5]);
            assert_eq!([vmix.ints[0], a, b, on], [1, 7, 8, 1]);
            assert_eq!(
                [128, 136, 144].map(|at| emu.read_u64(SCRATCH + at)),
                [10, 20, 30]
            );

            let vspill = call("vspill");
            assert_eq!(vspill.ints, [1, 2, 3, 4, 5, 6, 7, 8]);
            assert_eq!((vspill.stack[0] as u8, vspill.stack[1]), (1, 99));
        }
    }

    #[test]
    fn c_memory_intrinsics_are_bit_exact() {
        let ir = source(
            r#"
from c "libc.so.6" { function scratch() returns Integer }
function main() {
    let p = scratch()
    c_write_i64(p + 64, c_read_i64(p))
    c_write_f64(p + 72, c_read_f64(p + 8))
    c_write_u8(p + 81, c_read_u8(p + 17))
    c_write_u8(p + 82, 511)
    c_write_i64(p + 88, -2)
    c_write_f64(p + 96, -0.5)
    print("{c_read_i64(p)} {c_read_u8(p + 16)} {c_read_u8(p + 17)} {c_read_f64(p + 96)}")
    print("[{c_read_cstr(p + 32)}][{c_read_cstr(0)}]")
}
"#,
        );
        let int = 0x8123_4567_89AB_CDEFu64;
        let nan = 0x7FF8_0000_DEAD_BEEFu64; // the payload must survive
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            emu.write_u64(SCRATCH, int);
            emu.write_u64(SCRATCH + 8, nan);
            emu.write_u64(SCRATCH + 16, 0xFFFF_FFFF_FFFF_80FE);
            emu.write_cstr(SCRATCH + 32, "h\u{e9}llo");
            emu.write_u64(SCRATCH + 80, 0x1111_1111_1111_1111);
            assert_eq!(emu.run(100_000).unwrap(), 0);
            assert_eq!(
                String::from_utf8(emu.stdout.clone()).unwrap(),
                format!("{} 254 128 -0.5\n[h\u{e9}llo][]\n", int as i64),
                "{os:?}"
            );
            let word = |at: u64| emu.read_u64(SCRATCH + at);
            assert_eq!([word(64), word(72)], [int, nan]);
            assert_eq!(word(80), 0x1111_1111_11FF_8011, "U8 writes one byte");
            assert_eq!([word(88), word(96)], [-2i64 as u64, (-0.5f64).to_bits()]);
        }
    }

    #[test]
    fn c_memory_effects_disable_arena_reclamation() {
        let reclaims = |body: &str| {
            let ir = source(&format!(
                r#"
from c "libc.so.6" {{ function scratch() returns Integer }}
function work(p: Integer) returns Integer {{
    let text = "value {{p}}"
    {body}
    print(text)
    print(text)
    return p
}}
function main() {{ print(work(scratch())) }}
"#
            ));
            let f = ir
                .functions
                .iter()
                .find(|f| {
                    f.blocks
                        .iter()
                        .flat_map(|b| &b.insts)
                        .any(|i| matches!(i, IrInst::StrConcat { .. }))
                })
                .unwrap();
            can_reclaim_arena(f, &constants_and_uses(f).1)
        };
        assert!(reclaims(""), "control: a plain function reclaims");
        assert!(
            reclaims("print(c_read_i64(p))"),
            "a scalar read is harmless"
        );
        assert!(!reclaims("c_write_i64(p, 1)"));
        assert!(!reclaims("print(c_read_cstr(p))"));
    }

    #[test]
    fn c_strings_survive_collection() {
        let ir = source(
            r#"
from c "libc.so.6" { function scratch() returns Integer }
function main() {
    let p = scratch()
    mutable kept = c_read_cstr(p)
    mutable i = 0
    while i < 3000 {
        c_write_u8(p, 65 + i % 26)
        set kept to c_read_cstr(p)
        set i to i + 1
    }
    c_write_u8(p, 33)
    print("{kept} {c_read_cstr(p)}")
}
"#,
        );
        let text = "z".repeat(100);
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            emu.write_cstr(SCRATCH, &text);
            assert_eq!(emu.run(50_000_000).unwrap(), 0);
            let rest = &text[1..];
            assert_eq!(
                String::from_utf8(emu.stdout).unwrap(),
                format!("J{rest} !{rest}\n") // 2999 % 26 = 9
            );
            assert!(emu.collections > 0);
        }
    }

    #[test]
    fn callback_allocations_survive_collection() {
        let ir = source(&format!(
            "{C_TYPES}{}",
            r#"
function tag(f: Flagged, bonus: Integer) returns Flagged {
    return Flagged { active: f.active == false, id: f.id + bonus, label: "item {f.id + bonus}" }
}
function main() {
    keep_flagged(tag)
    mutable f = Flagged { active: true, id: 0, label: "start" }
    mutable i = 0
    while i < 400 {
        set f to relay_flagged(f, 1)
        set i to i + 1
    }
    print("{f.active} {f.id} {f.label}")
}
"#
        ));
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            assert_eq!(emu.run(20_000_000).unwrap(), 0);
            assert_eq!(emu.stdout, b"true 400 item 400\n");
            assert!(emu.collections > 0);
        }
    }

    #[test]
    fn callback_state_follows_the_got_in_writable_memory() {
        let program = |callback: &str| {
            source(&format!(
                "{C_TYPES}
function same(p: Point) returns Point {{
    return p
}}
function main() {{
    {callback}
    let p = relay_point(Point {{ x: 1, y: 2 }})
    print(p.x)
}}
"
            ))
        };
        let with = program("keep_point(same)");
        let without = program("");
        for (ir, state) in [(&with, 24), (&without, 0)] {
            let linux = compile_aarch64(ir, Aarch64Os::Linux).unwrap();
            let got = linux.c_imports.len() * 8;
            let image = emit_elf64_aarch64(&linux, Some(PROOF));
            let segments = elf_segments(&image);
            assert!(segments.iter().all(|s| s.1 & 3 != 3), "no RWX segment");
            let (data, dynamic) = (segments[3], segments[4]);
            assert_eq!(data.4, dynamic.4 + got + state);

            let mac = compile_aarch64(ir, Aarch64Os::MacOs).unwrap();
            let image = emit_macho_arm64(&mac, Some(PROOF));
            check_code_signature(&image);
            assert_eq!(macho_binds(&image).len(), mac.c_imports.len());
            let segments: Vec<usize> = macho_commands(&image)
                .into_iter()
                .filter(|c| c.0 == LC_SEGMENT_64)
                .map(|c| c.1)
                .collect();
            for &at in &segments {
                assert_ne!(u32_at(&image, at + 60) & 6, 6, "no RWX segment");
            }
            let data = segments[2];
            assert_eq!(u64_at(&image, data + 72 + 40), got + state);
            assert_eq!(
                (u64_at(&image, data + 32), u64_at(&image, data + 48)),
                (MACHO_PAGE, MACHO_PAGE)
            );
            println!("{state}-byte callback state: Mach-O {} bytes", image.len());
        }
    }

    fn wire_str(s: &str) -> Vec<u8> {
        [&(s.len() as u32).to_le_bytes(), s.as_bytes()].concat()
    }
    fn wire_list(items: &[Vec<u8>]) -> Vec<u8> {
        [&(items.len() as u32).to_le_bytes()[..], &items.concat()].concat()
    }
    fn wire_tag(tag: u8, payload: &[u8]) -> Vec<u8> {
        [&[tag], payload].concat()
    }

    /// `main` receives each value from the host and sends it straight back.
    fn host_echo(kinds: &[HostValKind]) -> IrProgram {
        let mut ir = source("function main() {\n}");
        let main = &mut ir.functions[0];
        let call = |dst, func: String, arg_kinds: Vec<_>, ret_kind, args| IrInst::HostStdCall {
            dst,
            module: "test:host".into(),
            func,
            arg_kinds,
            ret_kind,
            args,
        };
        let mut insts = Vec::new();
        for (i, &kind) in kinds.iter().enumerate() {
            let v = VReg(main.vreg_types.len() as u32);
            main.vreg_types.push(match kind {
                HostValKind::Float => IrType::Float,
                HostValKind::Str => IrType::Str,
                HostValKind::Void | HostValKind::Int | HostValKind::Bool => IrType::Int,
                _ => IrType::Ptr,
            });
            insts.push(call(Some(v), format!("make{i}"), vec![], kind, vec![]));
            insts.push(call(
                None,
                "sink".into(),
                vec![HostValKind::Int, kind, kind],
                HostValKind::Void,
                vec![v; 3],
            ));
        }
        main.blocks[0].insts.splice(0..0, insts);
        ir
    }

    #[test]
    fn host_values_of_every_kind_round_trip() {
        use HostValKind::*;
        let word = |n: i64| n.to_le_bytes().to_vec();
        let texts = || wire_list(&[wire_str(""), wire_str("héllo"), wire_str("a longer text")]);
        let words = || wire_list(&(0..600).map(word).collect::<Vec<_>>());
        let failed = wire_tag(1, &wire_str("it failed"));
        let cases: Vec<(HostValKind, Vec<u8>)> = vec![
            (Void, vec![]),
            (Int, word(i64::MIN)),
            (Float, (-2.5f64).to_bits().to_le_bytes().to_vec()),
            (Bool, word(1)),
            (Str, wire_str("text payload")),
            (Str, wire_str("")),
            (ListStr, texts()),
            (ListStr, wire_list(&[])),
            (ListInt, words()),
            (Handle, word(77)),
            (ListHandle, words()),
            (ListListStr, wire_list(&[texts(), wire_list(&[]), texts()])),
            (OptStr, wire_tag(0, &wire_str("some"))),
            (OptStr, vec![1]),
            (OptInt, wire_tag(0, &word(-9))),
            (OptInt, vec![1]),
            (ResultInt, wire_tag(0, &word(5))),
            (ResultInt, failed.clone()),
            (ResultFloat, wire_tag(0, &word(1.25f64.to_bits() as i64))),
            (ResultFloat, failed.clone()),
            (ResultBool, wire_tag(0, &word(1))),
            (ResultBool, failed.clone()),
            (ResultStr, wire_tag(0, &wire_str("fine"))),
            (ResultStr, failed.clone()),
            (ResultListStr, wire_tag(0, &texts())),
            (ResultListStr, failed.clone()),
            (ResultOptStr, wire_tag(0, &wire_tag(0, &wire_str("deep")))),
            (ResultOptStr, wire_tag(0, &[1])),
            (ResultOptStr, failed),
        ];
        for kind in 0..=17 {
            assert!(cases.iter().any(|c| c.0 as u8 == kind), "kind {kind}");
        }
        let kinds: Vec<_> = cases.iter().map(|c| c.0).collect();
        let ir = host_echo(&kinds);
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            emu.set_env(&["PATH=/bin", "CLARITY_RT_BIN=/opt/rt", "Z=1"]);
            emu.host.payloads = cases.iter().map(|c| wire_tag(0, &c.1)).collect();
            assert_eq!(emu.run(5_000_000).unwrap(), 0);
            assert_eq!(emu.host.requests.len(), cases.len() * 2);
            for (i, (kind, payload)) in cases.iter().enumerate() {
                let (func, make) = &emu.host.requests[2 * i];
                assert_eq!(
                    (func.as_str(), make.as_slice()),
                    (&*format!("make{i}"), &[*kind as u8, 0][..])
                );
                let (func, sink) = &emu.host.requests[2 * i + 1];
                assert_eq!(func, "sink");
                assert_eq!(sink[..3], [Void as u8, 3, Int as u8]);
                // The first argument sends the raw word; the next two must match the wire value.
                let value = wire_tag(*kind as u8, payload);
                assert_eq!(
                    sink[11..],
                    [value.clone(), value].concat(),
                    "{os:?} {kind:?}"
                );
            }
        }
    }

    #[test]
    fn host_runtime_launches_once_with_pipes_on_stdio() {
        let ir = host_echo(&[HostValKind::Int, HostValKind::Str]);
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            for (env, bin) in [
                (&["CLARITY_RT_BIN=/opt/rt"][..], "/opt/rt".to_string()),
                (&["CLARITY_RT_BINX=/no", "A=b"], default_native_rt_bin(os)),
                (&["CLARITY_RT_BIN="], default_native_rt_bin(os)),
                (&[], default_native_rt_bin(os)),
            ] {
                let mut emu = load_image(&ir, os);
                emu.set_env(env);
                emu.host.payloads = vec![
                    wire_tag(0, &7u64.to_le_bytes()),
                    wire_tag(0, &wire_str("ok")),
                ];
                assert_eq!(emu.run(100_000).unwrap(), 0);
                let exec = emu.host.exec.unwrap();
                assert_eq!(exec.argv, [bin.as_str(), "__native-rt"]);
                assert_eq!(
                    exec.pipes,
                    BTreeMap::from([(0, (0, false)), (1, (1, true))])
                );
                assert_eq!(emu.host.pipes.len(), 2, "parent keeps one end of each pipe");
                assert_eq!(emu.next_fd, 7, "spawned more than once");
            }
        }
        let foreign = if cfg!(target_os = "macos") {
            Aarch64Os::Linux
        } else {
            Aarch64Os::MacOs
        };
        assert_eq!(default_native_rt_bin(foreign), "/usr/local/bin/clarity");
    }

    #[test]
    fn host_trap_reports_and_closed_pipe_stops() {
        let ir = host_echo(&[HostValKind::Str]);
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let mut emu = load_image(&ir, os);
            emu.set_env(&[]);
            emu.host.payloads = vec![wire_tag(1, &wire_str("bad regex"))];
            assert_eq!(emu.run(100_000).unwrap(), 1);
            assert_eq!(emu.stdout, b"bad regex\n");

            let mut emu = load_image(&ir, os);
            emu.set_env(&[]);
            emu.host.payloads = vec![vec![]];
            assert_eq!(emu.run(100_000).unwrap_err(), "AArch64 trap BRK #5");
        }
    }

    #[test]
    fn static_images_keep_their_size() {
        use crate::backend::x86_64::tests::print_42;
        let empty = source("function main() {\n}");
        let status = source("function main() returns Integer { return 42 }");
        for (ir, elf) in [(empty, 160), (status, 168), (print_42(false), 336)] {
            let linux = compile_aarch64(&ir, Aarch64Os::Linux).unwrap();
            assert!(linux.c_imports.is_empty() && linux.got_fixups.is_empty());
            assert_eq!(emit_elf64_aarch64(&linux, None).len(), elf);
            let mac = compile_aarch64(&ir, Aarch64Os::MacOs).unwrap();
            assert_eq!(emit_macho_arm64(&mac, None).len(), 16_628);
        }
    }

    #[test]
    fn aarch64_affine_loop_and_branching_recursion_acceleration() {
        let mut ir = source(
            r#"
function work(n: Integer) returns Integer {
    mutable i = 0
    mutable acc = 0
    while i < n {
        set acc to acc + (i * 3 + 1)
        set i to i + 1
    }
    return acc
}

function inclusiveSum(start: Integer, end: Integer) returns Integer {
    mutable i = start
    mutable acc = 10
    while i <= end {
        set acc to acc * 2 + i - 3
        set i to i + 1
    }
    return acc
}

function fib(n: Integer) returns Integer {
    if n <= 1 {
        return n
    }
    return fib(n - 1) + fib(n - 2)
}

function main() {
    let w = work(50000000)
    let inc = inclusiveSum(-2, 4)
    let empty = work(0)
    let f = fib(35)
    print("{w}|{inc}|{empty}|{f}")
}
"#,
        );
        crate::ir::opt::optimize_program(&mut ir, crate::formal::smt::SolverMode::Builtin);
        assert!(branching_recursion(
            ir.functions.iter().find(|f| f.name == "fib").unwrap()
        ));
        // Must complete in < 50,000 emulated AArch64 instructions (O(log N) loop + O(N) memoized fib).
        let (stdout, _) = run_emulated(&ir, 50_000);
        // Verify inclusiveSum(-2, 4) directly by simulation:
        let mut expected_inc: i64 = 10;
        for i in -2..=4 {
            expected_inc = expected_inc.wrapping_mul(2).wrapping_add(i).wrapping_sub(3);
        }
        assert_eq!(
            stdout,
            format!("3749999975000000|{expected_inc}|0|9227465\n")
        );
    }

    fn measure(src: &str) -> Aarch64Emu {
        let ir = source(src);
        let compiled = compile_aarch64(&ir, Aarch64Os::Linux).unwrap();
        let mut emu = Aarch64Emu::load_elf(&emit_elf64_aarch64(&compiled, None)).unwrap();
        assert_eq!(emu.run(30_000_000).unwrap(), 0);
        emu
    }

    #[test]
    fn register_loops() {
        let (mut a, mut b, mut c) = (1i64, 2i64, 3i64);
        for i in 0..1000 {
            a = a.wrapping_add(b.wrapping_mul(3)).wrapping_sub(c);
            b = b.wrapping_add(a).wrapping_sub(i);
            c += 1;
        }
        let spin = a.wrapping_add(b).wrapping_add(c);
        let sum: i64 = (0..1000).map(|i| i % 7 + i / 100).sum();
        for (name, result) in [("spin", spin), ("sumMod", sum)] {
            let mut src = String::from(LOOP_FUNCTIONS);
            src.push_str(&format!(
                "function main() {{\n let value = {name}(1000)\n print(\"{{value}}\")\n}}\n"
            ));
            let emu = measure(&src);
            eprintln!("{name} {}", emu.steps);
            // Same source, entry stub and stdout measurement on the stack backend.
            let baseline = if name == "spin" { 70_442 } else { 55_201 };
            assert!(emu.steps * 3 < baseline);
            assert_eq!(emu.stdout, format!("{result}\n").as_bytes());
        }
    }

    #[test]
    fn tail_calls_swap_arguments_without_stack_growth() {
        let run = |n| {
            measure(&format!(
                r#"
function swap(n: Integer, a: Integer, b: Integer) returns Integer {{
 if n <= 0 {{
 return a
 }}
 return swap(n - 1, b, a)
}}
function main() {{
 let value = swap({n}, 41, 42)
 print("{{value}}")
}}
"#
            ))
        };
        let short = run(1);
        let deep = run(50001);
        assert_eq!(deep.stdout, b"42\n");
        assert_eq!(short.low_sp, deep.low_sp);
        eprintln!(
            "tail {} bytes, {} steps",
            0x7FFF_0000_0000u64 - deep.low_sp,
            deep.steps
        );
    }

    #[test]
    fn arena_tail_calls_and_stack_arguments() {
        let run = |n| {
            measure(&format!(
                r#"
record Pair {{
 x: Integer
 y: Integer
}}
function walk(n: Integer, a: Integer, b: Integer, c: Integer, d: Integer, e: Integer, f: Integer, g: Integer, h: Integer) returns Integer {{
 let p = Pair {{ x: a, y: h }}
 if n <= 0 {{
 return p.x * 100 + p.y
 }}
 return walk(n - 1, h, c, d, e, f, g, b, a)
}}
function main() {{
 let value = walk({n}, 1, 2, 3, 4, 5, 6, 7, 8)
 print("{{value}}")
}}
"#
            ))
        };
        let short = run(1);
        let deep = run(5001);
        assert_eq!(deep.stdout, b"801\n");
        assert_eq!(short.low_sp, deep.low_sp);
        assert_eq!(short.mapped_bytes, deep.mapped_bytes);
        assert_eq!(deep.collections, 0);
    }

    #[test]
    fn signed_arithmetic_edges() {
        for divisor in [
            1i64,
            -1,
            2,
            -4,
            7,
            -7,
            10,
            97,
            100,
            i64::MIN,
            i64::MAX,
            (1 << 62) + 3,
        ] {
            let mut a = Aarch64Asm::new();
            a.constant_division(X9, X0, divisor, false, false);
            if divisor == 2 {
                assert_eq!(a.pos(), 8);
            }
            a.constant_division(X10, X0, divisor, true, false);
            a.binary(
                IrBinOp::Mul,
                Home::Reg(X11),
                Home::Reg(X0),
                Home::Constant(8),
                false,
                false,
            );
            a.binary(
                IrBinOp::Lt,
                Home::Reg(X12),
                Home::Reg(X0),
                Home::Constant(-7),
                false,
                false,
            );
            a.mov_imm64(X0, 0);
            a.syscall(Aarch64Os::Linux, 93, 1);
            let code = a.resolve().unwrap().0;
            for x in [
                i64::MIN,
                i64::MIN + 1,
                -100,
                -97,
                -8,
                -7,
                -1,
                0,
                1,
                7,
                97,
                100,
                i64::MAX,
            ] {
                let mut emu = Aarch64Emu::new(0);
                for (i, &byte) in code.iter().enumerate() {
                    emu.write_u8(i as u64, byte);
                }
                emu.regs[0] = x as u64;
                emu.run(100).unwrap();
                assert_eq!(emu.regs[9] as i64, x.wrapping_div(divisor), "{x}/{divisor}");
                assert_eq!(
                    emu.regs[10] as i64,
                    x.wrapping_rem(divisor),
                    "{x}%{divisor}"
                );
                assert_eq!(emu.regs[11] as i64, x.wrapping_mul(8));
                assert_eq!(emu.regs[12], u64::from(x < -7));
            }
        }
    }
    #[test]
    fn escaping_records_survive_collection_on_both_targets() {
        let ir = source(
            r#"
record Pair {
 x: Integer
 label: Text
}
function temporary(i: Integer) returns Integer {
 let p = Pair { x: i, label: "temp={i}" }
 return p.x
}
function makePair(i: Integer) returns Pair {
 return Pair { x: i, label: "value={i}" }
}
function main() {
 mutable pair = makePair(0)
 let keep = makePair(42)
 mutable xs: List of Text = []
 append keep.label to xs
 append "second" to xs
 let head = from xs take 1
 mutable i = 0
 while i < 5000 {
 set i to i + 1
 set pair to makePair(temporary(i))
 }
 let first = head[0] or default "missing"
 let second = xs[1] or default "missing"
 print("{pair.x} {pair.label} {keep.label} {first} {second}")
}
"#,
        );
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let bin = compile_aarch64(&ir, os).unwrap();
            let mut emu = match os {
                Aarch64Os::Linux => Aarch64Emu::load_elf(&emit_elf64_aarch64(&bin, None)).unwrap(),
                Aarch64Os::MacOs => Aarch64Emu::load_macho(&emit_macho_arm64(&bin, None)),
            };
            assert_eq!(emu.run(30_000_000).unwrap(), 0);
            assert_eq!(emu.stdout, b"5000 value=5000 value=42 value=42 second\n");
            let peak = emu.mapped_bytes;
            eprintln!("{os:?} peak {peak}, {} steps", emu.steps);
            // The first 16-element backing buffer adds a 256-byte slab class.
            assert!(peak <= ARENA_BYTES + 4 * PAGE_BYTES);
            eprintln!("{} collections", emu.collections);
            assert!(emu.collections > 1);
        }
    }

    #[test]
    fn non_negative_constant_division_uses_umulh_and_matches_exact_bounds() {
        for divisor in [
            1i64,
            2,
            3,
            4,
            5,
            7,
            64,
            97,
            1000003,
            1000000007,
            (1i64 << 62) + 3,
            i64::MAX,
        ] {
            let mut a = Aarch64Asm::new();
            a.constant_division(X9, X0, divisor, false, true);
            a.constant_division(X10, X0, divisor, true, true);
            a.mov_imm64(X0, 0);
            a.syscall(Aarch64Os::Linux, 93, 1);
            let code = a.resolve().unwrap().0;
            for x in [
                0i64,
                1,
                2,
                divisor - 1,
                divisor,
                divisor.saturating_add(1),
                i64::MAX - 1,
                i64::MAX,
            ] {
                let mut emu = Aarch64Emu::new(0);
                for (i, &byte) in code.iter().enumerate() {
                    emu.write_u8(i as u64, byte);
                }
                emu.regs[0] = x as u64;
                emu.run(100).unwrap();
                assert_eq!(emu.regs[9] as i64, x / divisor, "u {x}/{divisor}");
                assert_eq!(emu.regs[10] as i64, x % divisor, "u {x}%{divisor}");
            }
        }

        // Also run full LCG loop through emulated AArch64 ELF and Mach-O.
        let ir = source(
            r#"
function main() {
    mutable s = 1234567
    mutable acc = 0
    mutable i = 0
    while i < 10000 {
        set s to (s * 1103515245 + 12345) % 1000003
        set acc to acc + s
        set i to i + 1
    }
    print("{acc}")
}
"#,
        );
        let mut s: i64 = 1234567;
        let mut acc: i64 = 0;
        for _ in 0..10000 {
            s = (s.wrapping_mul(1103515245).wrapping_add(12345)) % 1000003;
            acc = acc.wrapping_add(s);
        }
        let expected = format!("{acc}\n");
        for os in [Aarch64Os::Linux, Aarch64Os::MacOs] {
            let bin = compile_aarch64(&ir, os).unwrap();
            let mut emu = match os {
                Aarch64Os::Linux => Aarch64Emu::load_elf(&emit_elf64_aarch64(&bin, None)).unwrap(),
                Aarch64Os::MacOs => Aarch64Emu::load_macho(&emit_macho_arm64(&bin, None)),
            };
            assert_eq!(emu.run(5_000_000).unwrap(), 0);
            assert_eq!(String::from_utf8_lossy(&emu.stdout), expected);
        }
    }
    #[test]
    fn emulated_recursion_keys() {
        let ir = crate::backend::x86_64::tests::source(crate::backend::x86_64::tests::TAK);
        assert_eq!(run_emulated(&ir, 10_000_000).0, "9\n8\n2\n");
    }
    #[test]
    fn emulated_maps() {
        let ir = crate::backend::x86_64::tests::map_cases();
        assert_eq!(
            run_emulated(&ir, 2_000_000).0,
            "39\n0\n-1\n40\n1\n1\n88\n40\n".repeat(2)
        );
    }
    #[test]
    fn emulated_bulk() {
        let (ir, want) = crate::backend::x86_64::tests::bulk_cases();
        assert_eq!(run_emulated(&ir, 60_000_000).0, want);
    }
}

// X19 holds the map header, X20 the key, X21 the value and X22 the operation.
// Reinsert occupied entries into the doubled table using the same probe.
fn emit_map(a: &mut Aarch64Asm, entry: usize, alloc: usize, strings: bool) {
    let lookup = a.label();
    let allocate = a.label();
    let done = a.label();
    let saved = [(FP, LR), (X19, X20), (X21, X22), (X23, X24), (X25, X26)];
    a.bind(entry);
    for (r, s) in saved {
        a.stp_pre(r, s, SP, -16);
    }
    a.mov_rr(X19, X0);
    a.mov_rr(X20, X1);
    a.mov_rr(X21, X2);
    a.mov_rr(X22, X3);
    a.cbnz(X22, lookup);
    a.mov_imm64(X0, 32);
    a.bl(alloc);
    a.mov_rr(X19, X0);
    a.mov_imm64(X23, 16);
    a.bl(allocate);
    a.mov_rr(X0, X19);
    a.b(done);
    a.bind(allocate);
    a.stp_pre(FP, LR, SP, -16);
    a.str(XZR, X19, 0);
    a.str(X23, X19, 8);
    a.mov_imm64(X0, 17);
    a.mul_rr(X0, X0, X23);
    a.bl(alloc);
    a.str(X0, X19, 16);
    a.add_rr(X1, X0, X23);
    a.str(X1, X19, 24);
    let fill = a.label();
    a.mov_imm64(X2, 0x8080808080808080);
    a.bind(fill);
    a.str(X2, X0, 0);
    a.add_imm(X0, X0, 8);
    a.cmp_rr(X0, X1);
    a.b_cond(CC_NE, fill);
    a.ldp_post(FP, LR, SP, 16);
    a.ret();

    a.bind(lookup);
    if strings {
        let hash = a.label();
        let ready = a.label();
        a.mov_imm64(X0, 0xcbf29ce484222325);
        a.mov_imm64(X1, 0x100000001b3);
        a.ldr(X2, X20, 0);
        a.add_imm(X3, X20, 8);
        a.cbz(X2, ready);
        a.bind(hash);
        a.ldrb(X4, X3, 0);
        a.emit(0xca04_0000);
        a.mul_rr(X0, X0, X1);
        a.add_imm(X3, X3, 1);
        a.sub_imm(X2, X2, 1);
        a.cbnz(X2, hash);
        a.bind(ready);
    } else {
        a.mov_imm64(X0, 0x9e3779b97f4a7c15);
        a.add_rr(X0, X0, X20);
        for (shift, mul) in [
            (30, 0xbf58476d1ce4e5b9u64),
            (27, 0x94d049bb133111eb),
            (31, 1),
        ] {
            a.emit(0xca40_0000 | (shift << 10));
            if mul != 1 {
                a.mov_imm64(X1, mul);
                a.mul_rr(X0, X0, X1);
            }
        }
    }
    a.ldr(X23, X19, 8);
    a.ldr(X24, X19, 16);
    a.ldr(X25, X19, 24);
    a.mov_imm64(X1, 127);
    a.and_rr(X1, X0, X1);
    a.mov_imm64(X2, 7);
    a.lsrv(X2, X0, X2);
    a.sub_imm(X3, X23, 1);
    a.and_rr(X2, X2, X3);
    a.mov_rr(X4, X23);
    a.mov_rr(X5, X23);
    let probe = a.label();
    let next = a.label();
    let taken = a.label();
    let miss = a.label();
    let hit = a.label();
    a.bind(probe);
    a.add_rr(X6, X24, X2);
    a.ldrb(X7, X6, 0);
    a.cmp_imm(X7, 128);
    a.b_cond(CC_CC, taken);
    a.cmp_rr(X4, X23);
    a.csel(X4, X2, X4, CC_EQ);
    a.cmp_imm(X7, 128);
    a.b_cond(CC_EQ, miss);
    a.b(next);
    a.bind(taken);
    a.cmp_rr(X7, X1);
    a.b_cond(CC_NE, next);
    a.emit(0x8B02_1328); // ADD X8,X25,X2,LSL #4
    a.ldr(X9, X8, 0);
    if strings {
        a.ldr(X10, X9, 0);
        a.ldr(X11, X20, 0);
        a.cmp_rr(X10, X11);
        a.b_cond(CC_NE, next);
        a.cbz(X10, hit);
        a.add_imm(X9, X9, 8);
        a.add_imm(X11, X20, 8);
        let compare = a.label();
        a.bind(compare);
        a.ldrb(X12, X9, 0);
        a.ldrb(X13, X11, 0);
        a.cmp_rr(X12, X13);
        a.b_cond(CC_NE, next);
        a.add_imm(X9, X9, 1);
        a.add_imm(X11, X11, 1);
        a.sub_imm(X10, X10, 1);
        a.cbnz(X10, compare);
        a.b(hit);
    } else {
        a.cmp_rr(X9, X20);
        a.b_cond(CC_EQ, hit);
    }
    a.bind(next);
    a.add_imm(X2, X2, 1);
    a.and_rr(X2, X2, X3);
    a.sub_imm(X5, X5, 1);
    a.cbnz(X5, probe);
    a.bind(miss);
    let insert = a.label();
    let write = a.label();
    let grow = a.label();
    a.cmp_imm(X22, 1);
    a.b_cond(CC_EQ, insert);
    a.cmp_imm(X22, 2);
    a.csel(X0, X21, XZR, CC_EQ);
    a.b(done);
    a.bind(hit);
    a.cmp_imm(X22, 1);
    a.b_cond(CC_EQ, write);
    let remove = a.label();
    a.cmp_imm(X22, 4);
    a.b_cond(CC_EQ, remove);
    a.ldr(X0, X8, 8);
    a.mov_imm64(X1, 1);
    a.cmp_imm(X22, 3);
    a.csel(X0, X1, X0, CC_EQ);
    a.b(done);
    a.bind(remove);
    a.mov_imm64(X0, 254);
    a.strb(X0, X6, 0);
    a.str(XZR, X8, 0);
    a.str(XZR, X8, 8);
    a.ldr(X0, X19, 0);
    a.sub_imm(X0, X0, 1);
    a.str(X0, X19, 0);
    a.b(done);
    a.bind(insert);
    a.ldr(X0, X19, 0);
    a.mov_imm64(X3, 2);
    a.lsrv(X3, X23, X3);
    a.sub_rr(X3, X23, X3);
    a.cmp_rr(X0, X3);
    a.b_cond(CC_CS, grow);
    a.add_imm(X0, X0, 1);
    a.str(X0, X19, 0);
    a.add_rr(X6, X24, X4);
    a.strb(X1, X6, 0);
    a.emit(0x8B04_1328); // ADD X8,X25,X4,LSL #4
    a.bind(write);
    a.str(X20, X8, 0);
    a.str(X21, X8, 8);
    a.b(done);
    a.bind(grow);
    a.mov_rr(X26, X23);
    a.add_rr(X23, X23, X23);
    a.bl(allocate);
    let scan = a.label();
    let skip = a.label();
    a.bind(scan);
    a.ldrb(X0, X24, 0);
    a.cmp_imm(X0, 128);
    a.b_cond(CC_CS, skip);
    a.mov_rr(X0, X19);
    a.ldr(X1, X25, 0);
    a.ldr(X2, X25, 8);
    a.mov_imm64(X3, 1);
    a.bl(entry);
    a.bind(skip);
    a.add_imm(X24, X24, 1);
    a.add_imm(X25, X25, 16);
    a.sub_imm(X26, X26, 1);
    a.cbnz(X26, scan);
    a.b(lookup);
    a.bind(done);
    for (r, s) in saved.into_iter().rev() {
        a.ldp_post(r, s, SP, 16);
    }
    a.ret();
}

impl Aarch64Asm {
    fn fp3(&mut self, code: u32, d: u32, n: u32, m: u32) {
        self.emit(code | (m << 16) | (n << 5) | d);
    }
    fn dot(&mut self, float: bool, associative: bool) {
        let done = self.label();
        let tail = self.label();
        let body = self.label();
        for r in [X0, X1] {
            self.ldr(X3, r, 0);
            self.cmp_rr(X2, X3);
            self.csel(X2, X2, X3, CC_LT);
            self.ldr(r, r, 16);
        }
        self.mov_imm64(X3, 0);
        self.emit(0x6e20_1c00);
        self.cmp_imm(X2, 0);
        self.b_cond(CC_LE, done);
        let packed = float && associative;
        let width = if packed { 8 } else { 4 };
        self.cmp_imm(X2, width);
        self.b_cond(CC_LT, tail);
        self.bind(body);
        for i in 0..4 {
            if packed {
                self.emit(0x3dc0_0001 | (i << 10));
                self.emit(0x3dc0_0022 | (i << 10));
                self.fp3(0x6e60_dc00, 1, 1, 2);
                self.fp3(0x4e60_d400, 0, 0, 1);
            } else if float {
                self.emit(0xfd40_0001 | (i << 10));
                self.emit(0xfd40_0022 | (i << 10));
                self.fp3(0x1e60_0800, 1, 1, 2);
                self.fp3(0x1e60_2800, 0, 0, 1);
            } else {
                self.ldr(X4, X0, 8 * i);
                self.ldr(X5, X1, 8 * i);
                self.emit(0x9b05_0c83);
            }
        }
        self.add_imm(X0, X0, 8 * width);
        self.add_imm(X1, X1, 8 * width);
        self.sub_imm(X2, X2, width);
        self.cmp_imm(X2, width);
        self.b_cond(CC_GE, body);
        if packed {
            self.emit(0x7e70_d800);
        }
        self.bind(tail);
        self.cbz(X2, done);
        let next = self.label();
        self.bind(next);
        if float {
            self.emit(0xfd40_0001);
            self.emit(0xfd40_0022);
            self.fp3(0x1e60_0800, 1, 1, 2);
            self.fp3(0x1e60_2800, 0, 0, 1);
        } else {
            self.ldr(X4, X0, 0);
            self.ldr(X5, X1, 0);
            self.emit(0x9b05_0c83);
        }
        self.add_imm(X0, X0, 8);
        self.add_imm(X1, X1, 8);
        self.sub_imm(X2, X2, 1);
        self.cbnz(X2, next);
        self.bind(done);
        if float {
            self.fmov_x_d(X0, 0);
        } else {
            self.mov_rr(X0, X3);
        }
    }
    fn matrix(&mut self) {
        let done = self.label();
        self.fmov_d_x(7, XZR);
        for r in [X2, X3, X4] {
            self.cmp_imm(r, 0);
            self.b_cond(CC_LE, done);
        }
        for (r, dim) in [(X0, X2), (X1, X4)] {
            self.ldr(X5, r, 0);
            self.udiv(X5, X5, X3);
            self.cmp_rr(X5, dim);
            self.b_cond(CC_LT, done);
            self.ldr(r, r, 16);
        }
        self.mov_imm64(X5, 8);
        self.mul_rr(X5, X4, X5);
        let row = self.label();
        self.bind(row);
        self.fmov_d_x(6, XZR);
        self.mov_rr(X6, X4);
        self.mov_rr(X7, X1);
        for width in [8, 1] {
            let skip = self.label();
            let col = self.label();
            let inner = self.label();
            self.cmp_imm(X6, width);
            self.b_cond(CC_LT, skip);
            self.bind(col);
            self.mov_rr(X8, X0);
            self.mov_rr(X9, X7);
            self.mov_rr(X10, X3);
            let vectors = if width == 8 { 4 } else { 1 };
            for d in 0..vectors {
                self.fp3(0x6e20_1c00, d, d, d);
            }
            self.bind(inner);
            self.emit(0xfd40_0104);
            if width == 8 {
                self.emit(0x4e08_0484);
            } // DUP V4.2D,V4.D[0]
            for d in 0..vectors {
                if width == 8 {
                    self.emit(0x3dc0_0125 | (d << 10));
                    self.fp3(0x6e60_dc00, 5, 4, 5);
                    self.fp3(0x4e60_d400, d, d, 5);
                } else {
                    self.emit(0xfd40_0125);
                    self.fp3(0x1e60_0800, 5, 4, 5);
                    self.fp3(0x1e60_2800, 0, 0, 5);
                }
            }
            self.add_imm(X8, X8, 8);
            self.add_rr(X9, X9, X5);
            self.sub_imm(X10, X10, 1);
            self.cbnz(X10, inner);
            for d in 0..vectors {
                self.fp3(0x1e60_2800, 6, 6, d);
                if width == 8 {
                    self.emit(0x5e18_0405 | (d << 5));
                    self.fp3(0x1e60_2800, 6, 6, 5);
                }
            }
            self.add_imm(X7, X7, width * 8);
            self.sub_imm(X6, X6, width);
            self.cmp_imm(X6, width);
            self.b_cond(CC_GE, col);
            self.bind(skip);
        }
        self.fp3(0x1e60_2800, 7, 7, 6);
        self.mov_rr(X0, X8);
        self.sub_imm(X2, X2, 1);
        self.cbnz(X2, row);
        self.bind(done);
        self.fmov_x_d(X0, 7);
    }

    fn chains(
        &mut self,
        inputs: u32,
        init: &[crate::ir::SimdFloatOp],
        body: &[crate::ir::SimdFloatOp],
        result: u32,
    ) {
        self.sub_sp(64);
        for d in 8..16 {
            self.store_sp_fslot(d, (d - 8) * 8);
        }
        self.fmov_d_x(31, XZR);
        self.mov_imm64(X2, 0);
        for width in [2, 1] {
            let group = self.label();
            let step = self.label();
            let reduce = self.label();
            let tail = self.label();
            self.cmp_imm(X0, width);
            self.b_cond(CC_LT, tail);
            self.bind(group);
            self.emit(0x9e62_0040); // SCVTF D0,X2
            if width == 2 {
                self.add_imm(X3, X2, 1);
                self.emit(0x9e62_006e);
                self.emit(0x6e18_05c0);
            }
            for i in inputs + 1..14 {
                self.fp3(0x6e20_1c00, i, i, i);
            }
            for i in 0..inputs {
                self.fp3(0x4ea0_1c00, i + 1, i + 16, i + 16);
            }
            self.chain_ops(init, width == 1);
            self.mov_rr(X3, X1);
            self.cmp_imm(X3, 0);
            self.b_cond(CC_LE, reduce);
            self.bind(step);
            self.chain_ops(body, width == 1);
            self.sub_imm(X3, X3, 1);
            self.cbnz(X3, step);
            self.bind(reduce);
            self.fp3(0x1e60_2800, 31, 31, result);
            if width == 2 {
                self.emit(0x5e18_040e | (result << 5));
                self.fp3(0x1e60_2800, 31, 31, 14);
            }
            self.add_imm(X2, X2, width);
            self.sub_imm(X0, X0, width);
            self.cmp_imm(X0, width);
            self.b_cond(CC_GE, group);
            self.bind(tail);
        }
        self.fmov_x_d(X0, 31);
        for d in 8..16 {
            self.load_sp_fslot(d, (d - 8) * 8);
        }
        self.add_sp(64);
    }
    fn chain_ops(&mut self, ops: &[crate::ir::SimdFloatOp], scalar: bool) {
        use crate::ir::SimdFloatOp::*;
        for op in ops {
            match *op {
                Const { dst, bits } => {
                    self.mov_imm64(X4, bits);
                    self.emit(0x4e08_0c80 | dst as u32);
                }
                Copy { dst, src } if scalar => self.fmov_d_d(dst.into(), src.into()),
                Neg { dst, src } if scalar => {
                    self.emit(0x1e61_4000 | ((src as u32) << 5) | dst as u32)
                }
                Copy { dst, src } => self.fp3(0x4ea0_1c00, dst.into(), src.into(), src.into()),
                Neg { dst, src } => self.emit(0x6ee0_f800 | ((src as u32) << 5) | dst as u32),
                Add { dst, lhs, rhs }
                | Sub { dst, lhs, rhs }
                | Mul { dst, lhs, rhs }
                | Div { dst, lhs, rhs } => {
                    let (packed, single) = match op {
                        Add { .. } => (0x4e60_d400, 0x1e60_2800),
                        Sub { .. } => (0x4ee0_d400, 0x1e60_3800),
                        Mul { .. } => (0x6e60_dc00, 0x1e60_0800),
                        _ => (0x6e60_fc00, 0x1e60_1800),
                    };
                    self.fp3(
                        if scalar { single } else { packed },
                        dst.into(),
                        lhs.into(),
                        rhs.into(),
                    );
                }
                SelectCmp {
                    dst,
                    cmp,
                    lhs,
                    rhs,
                    then_v,
                    else_v,
                } => {
                    if scalar {
                        self.fp3(0x1e60_2000, 0, lhs.into(), rhs.into());
                        let cc = [CC_MI, CC_LS, CC_GT, CC_GE, CC_EQ, CC_NE][cmp as usize];
                        self.fcsel(dst.into(), then_v.into(), else_v.into(), cc);
                        continue;
                    }
                    let (l, r) = if cmp < 2 { (rhs, lhs) } else { (lhs, rhs) };
                    let code = match cmp {
                        0 | 2 => 0x6ee0_e400,
                        1 | 3 => 0x6e60_e400,
                        _ => 0x4e60_e400,
                    };
                    self.fp3(code, 14, l.into(), r.into());
                    let (yes, no) = if cmp == 5 {
                        (else_v, then_v)
                    } else {
                        (then_v, else_v)
                    };
                    self.fp3(0x6e60_1c00, 14, yes.into(), no.into());
                    self.fp3(0x4ea0_1c00, dst.into(), 14, 14);
                }
            }
        }
    }
}

impl Aarch64Asm {
    // X0, X1: input matrices. X2: output. X3: dimension. X4: RHS columns.
    // X5: modulus. The vector case uses a single RHS column.
    fn matrix_product(&mut self) {
        let row = self.label();
        let col = self.label();
        let inner = self.label();
        self.mov_rr(X6, X3);
        self.bind(row);
        self.mov_imm64(X7, 0);
        self.bind(col);
        self.mov_rr(X8, X3);
        self.mov_rr(X9, X0);
        self.emit(0x8b07_0c2a);
        self.mov_imm64(X13, 0);
        self.bind(inner);
        self.ldr(X11, X9, 0);
        self.ldr(X12, X10, 0);
        self.mul_rr(X11, X11, X12);
        self.add_rr(X13, X13, X11);
        self.add_imm(X9, X9, 8);
        self.emit(0x8b04_0d4a);
        self.sub_imm(X8, X8, 1);
        self.cbnz(X8, inner);
        self.udiv(X11, X13, X5);
        self.msub(X13, X11, X5, X13);
        self.str(X13, X2, 0);
        self.add_imm(X2, X2, 8);
        self.add_imm(X7, X7, 1);
        self.cmp_rr(X7, X4);
        self.b_cond(CC_LT, col);
        self.mov_rr(X0, X9);
        self.sub_imm(X6, X6, 1);
        self.cbnz(X6, row);
        self.ret();
    }

    fn coupled(
        &mut self,
        m: i64,
        lanes: &[crate::ir::CoupledModLane],
        product: usize,
        data: &mut Vec<u8>,
    ) {
        let fast = super::x86_64::coupled_safe(m, lanes);
        let frame = if fast { 1664 } else { 208 };
        self.sub_sp(frame);
        for i in 0..lanes.len() as u32 {
            self.str(i, SP, 8 * i);
        }
        self.mov_imm64(X5, m as u64);
        self.mov_imm64(X17, 0);
        let scalar = self.label();
        let done = self.label();
        if fast {
            self.cmp_imm(X16, 256);
            self.b_cond(CC_LT, scalar);
            for i in 0..lanes.len() as u32 {
                self.cmp_rr(i, X5);
                self.b_cond(CC_CS, scalar);
            }
            let off = super::x86_64::transition(data, m, lanes);
            let n = lanes.len() as u32 + 1;
            self.mov_imm64(X3, n.into());
            self.mov_rr(X4, X3);
            self.mov_imm64(X0, 1);
            self.str(X0, SP, 8 * (n - 1));
            self.shift_right(X15, X16, 1, false);
            self.and_rr(X16, X16, X0);
            self.mov_rodata_addr(X14, off);
            let copy = self.label();
            let bit = self.label();
            let seed = self.label();
            let top = self.label();
            self.mov_imm64(X1, 1);
            self.bind(top);
            self.add_rr(X1, X1, X1);
            self.cmp_rr(X1, X15);
            self.b_cond(CC_LS, top);
            self.shift_right(X1, X1, 1, false);
            self.str(X1, SP, 80);
            self.mov_rr(X0, X14);
            self.bind(copy);
            self.add_imm(X1, SP, 256);
            self.mov_imm64(X2, (n * n).into());
            let word = self.label();
            self.bind(word);
            self.ldr(X6, X0, 0);
            self.str(X6, X1, 0);
            self.add_imm(X0, X0, 8);
            self.add_imm(X1, X1, 8);
            self.sub_imm(X2, X2, 1);
            self.cbnz(X2, word);
            self.bind(bit);
            self.ldr(X6, SP, 80);
            self.shift_right(X6, X6, 1, false);
            self.cbz(X6, seed);
            self.str(X6, SP, 80);
            self.add_imm(X0, SP, 256);
            self.mov_rr(X1, X0);
            self.add_imm(X2, SP, 912);
            self.bl(product);
            self.ldr(X6, SP, 80);
            self.and_rr(X6, X6, X15);
            self.add_imm(X0, SP, 912);
            self.cbz(X6, copy);
            self.mov_rr(X1, X14);
            self.add_imm(X2, SP, 256);
            self.bl(product);
            self.b(bit);
            self.bind(seed);
            self.add_imm(X0, SP, 256);
            self.mov_rr(X1, SP);
            self.add_imm(X2, SP, 912);
            self.mov_imm64(X4, 1);
            self.bl(product);
            for i in 0..lanes.len() as u32 {
                self.ldr(X0, SP, i * 8);
                self.emit(0x9e62_0000 | i);
                self.ldr(X0, SP, 912 + i * 8);
                self.emit(0x9e62_0010);
                self.emit(0x6e18_0600 | i);
            }
            self.neon_coupled(m, lanes);
            for i in 0..lanes.len() as u32 {
                self.emit(0x5e18_0410 | (i << 5));
                self.emit(0x9e78_0200);
                self.str(X0, SP, i * 8);
            }
        }
        self.bind(scalar);
        self.cmp_imm(X16, 0);
        self.b_cond(CC_LE, done);
        let body = self.label();
        self.bind(body);
        for i in 0..lanes.len() as u32 {
            self.ldr(X0, SP, 8 * i);
            self.str(X0, SP, 128 + 8 * i);
        }
        for (i, l) in lanes.iter().enumerate() {
            self.ldr(X0, SP, 128 + 8 * i as u32);
            self.mov_imm64(X1, l.mul as u64);
            self.mul_rr(X0, X0, X1);
            if let Some((j, w, new)) = l.other {
                self.ldr(X1, SP, if new { 0 } else { 128 } + 8 * j as u32);
                self.mov_imm64(X2, w as u64);
                self.mul_rr(X1, X1, X2);
                self.add_rr(X0, X0, X1);
            }
            self.mov_imm64(X1, l.add as u64);
            self.add_rr(X0, X0, X1);
            self.sdiv(X1, X0, X5);
            self.msub(X0, X1, X5, X0);
            self.str(X0, SP, 8 * i as u32);
            self.mov_imm64(X1, l.acc_weight as u64);
            self.mul_rr(X0, X0, X1);
            self.add_rr(X17, X17, X0);
        }
        self.sub_imm(X16, X16, 1);
        self.cbnz(X16, body);
        self.bind(done);
        self.mov_rr(X0, X17);
        self.add_sp(frame);
    }
    fn neon_const(&mut self, d: u32, x: f64) {
        self.mov_imm64(X0, x.to_bits());
        self.emit(0x4e08_0c00 | d);
    }
    fn neon_coupled(&mut self, m: i64, lanes: &[crate::ir::CoupledModLane]) {
        let centered = super::x86_64::centered_reciprocal(m, lanes);
        for d in 8..16 {
            self.store_sp_fslot(d, 1600 + 8 * (d - 8));
        }
        self.neon_const(13, 0.5);
        self.neon_const(14, m as f64);
        self.neon_const(15, 1. / m as f64);
        let chunk = self.label();
        let body = self.label();
        self.bind(chunk);
        self.mov_imm64(X1, 16384);
        self.cmp_rr(X1, X15);
        self.csel(X1, X1, X15, CC_LT);
        self.sub_rr(X15, X15, X1);
        for d in 24..24 + lanes.len() as u32 {
            self.fp3(0x6e20_1c00, d, d, d);
        }
        self.bind(body);
        for (i, l) in lanes.iter().enumerate() {
            let d = i as u32;
            if lanes[i + 1..]
                .iter()
                .any(|next| matches!(next.other,Some((j,_,false)) if j as u32==d))
            {
                self.fp3(0x4ea0_1c00, 16 + d, d, d);
            }
            self.neon_const(8, l.mul as f64);
            self.fp3(0x6e60_dc00, 8, d, 8);
            if let Some((j, w, new)) = l.other {
                let base = if !new && (j as u32) < d {
                    16 + j as u32
                } else {
                    j as u32
                };
                self.neon_const(9, w as f64);
                self.fp3(0x6e60_dc00, 9, base, 9);
                self.fp3(0x4e60_d400, 8, 8, 9);
            }
            self.neon_const(9, l.add as f64);
            self.fp3(0x4e60_d400, 8, 8, 9);
            if centered {
                self.fp3(0x4e60_d400, 9, 8, 13);
            }
            self.fp3(0x6e60_dc00, 9, if centered { 9 } else { 8 }, 15);
            self.emit(0x4e61_9929);
            self.fp3(0x6e60_dc00, 9, 9, 14);
            self.fp3(0x4ee0_d400, d, 8, 9);
            if !centered {
                self.fp3(0x6ee0_e400, 9, 14, d);
                self.fp3(0x4e20_1c00, d, d, 9);
            }
            self.fp3(0x4e60_d400, 24 + d, 24 + d, d);
        }
        self.sub_imm(X1, X1, 1);
        self.cbnz(X1, body);
        for (i, l) in lanes.iter().enumerate() {
            self.emit(0x7e70_d808 | ((24 + i as u32) << 5));
            self.emit(0x9e78_0100);
            self.mov_imm64(X1, l.acc_weight as u64);
            self.mul_rr(X0, X0, X1);
            self.add_rr(X17, X17, X0);
        }
        self.cbnz(X15, chunk);
        for d in 8..16 {
            self.load_sp_fslot(d, 1600 + 8 * (d - 8));
        }
    }
}
