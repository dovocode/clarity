//! Direct zero-dependency Windows x86_64 PE32+ executable emitter with embedded
//! Clarity BLAKE3 proof certificate section (`.cproof`).

use super::wasm::{WireShape, host_header};
use super::x86_64::{NativeTarget, RuntimeNeeds, fused_print_int, use_counts};
use crate::ir::{
    CAbiType as C, CMemWidth, HostValKind, c_struct_layout, resolve_c_arg_types, resolve_c_ret_type,
};
use std::collections::HashMap;

use crate::ir::{
    BlockId, FuncId, IrBinOp, IrFunction, IrInst, IrProgram, IrTerminator, IrType, IrUnaryOp,
    SlotId, VReg,
};

pub const CLARITY_PE_PROOF_SECTION: &[u8; 8] = b".cproof\0";

const IMAGE_BASE: u64 = 0x0000_0001_4000_0000;
const SECTION_ALIGN: u32 = 0x1000;
const FILE_ALIGN: u32 = 0x200;
const DOS_HEADER_SIZE: usize = 0x80;
const TEXT_RVA: u32 = 0x1000;
// Match the usual Linux limit. Commit it all because frames can exceed a page
// and generated prologues do not probe the guard page.
const STACK_SIZE: u64 = 8 << 20;

const KERNEL32_IMPORTS: &[&str] = &[
    "GetStdHandle",
    "WriteFile",
    "VirtualAlloc",
    "ExitProcess",
    "GetTickCount64",
    "CreateFileW",
    "ReadFile",
    "CloseHandle",
    "CreatePipe",
    "SetHandleInformation",
    "CreateProcessA",
    "GetEnvironmentVariableA",
    "MultiByteToWideChar",
];

#[derive(Clone, Copy)]
#[repr(usize)]
enum WinImport {
    GetStdHandle = 0,
    WriteFile = 1,
    VirtualAlloc = 2,
    ExitProcess = 3,
    GetTickCount64 = 4,
    CreateFileW = 5,
    ReadFile = 6,
    CloseHandle = 7,
    CreatePipe,
    SetHandleInformation,
    CreateProcessA,
    GetEnvironmentVariableA,
    MultiByteToWideChar,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum Reg {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
}
use Reg::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Label {
    Func(FuncId),
    Block(FuncId, BlockId),
    Helper(PeHelper),
    Local(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum PeHelper {
    HostEnsure,
    HostTrap,
    HostError,
    HostRaw(bool),
    HostScalar(bool),
    HostValue(bool, HostValKind),
    Map(bool),
    Alloc,
    PrintStr,
    PrintInt,
    IntToStr,
    FloatToStr,
    BoolToStr,
    Concat,
    StrEq,
    StrContains,
    Percent,
    ListNew,
    ListAppend,
    ListGet,
    ListTake,
    FileRead,
    FileWrite,
    WidePath,
    ClockMs,
    ServeHttp,
    StrToCstr,
    FromCstr,
    Trap,
}

struct IatFixup {
    code_offset: usize,
    import: WinImport,
}

struct ExtIatFixup {
    code_offset: usize,
    ext_idx: usize,
}

struct ExtImport {
    dll: String,
    symbol: String,
}

struct RodataFixup {
    code_offset: usize,
    rodata_offset: usize,
}

const WSADATA_SIZE: i64 = 408;
// Wine sockets are nonblocking, which the runtime reads as a broken pipe. Bash
// makes the socket blocking when it reads a script from stdin, then becomes the
// runtime. The script accepts both Unix and Z:\ paths.
const SHELL: &[u8] = b"Z:\\bin\\bash -s -- ";
const SHELL_SCRIPT: &[u8] = b"p=${1#[Zz]:};exec \"${p//\\\\//}\" \"$2\"\n";
const WIN_ARGS: [Reg; 4] = [Rcx, Rdx, R8, R9];

fn indirect_struct(ty: &C) -> bool {
    matches!(ty, C::Struct(_)) && !matches!(ty.size_align(8).0, 1 | 2 | 4 | 8)
}

struct PeEmitter {
    has_callbacks: bool,
    state_refs: Vec<usize>,
    callbacks: Vec<(FuncId, Vec<C>, C, Label)>,
    code: Vec<u8>,
    rodata: Vec<u8>,
    labels: HashMap<Label, usize>,
    rel32_fixups: Vec<(usize, Label)>,
    iat_fixups: Vec<IatFixup>,
    ext_imports: Vec<ExtImport>,
    ext_iat_fixups: Vec<ExtIatFixup>,
    rodata_fixups: Vec<RodataFixup>,
    strings: Vec<usize>,
    yes_off: usize,
    no_off: usize,
    nl_off: usize,
    next_local: u32,
    vreg_count: usize,
    host_values: Vec<(bool, HostValKind)>,
}

impl PeEmitter {
    fn new(program: &IrProgram, h: &RuntimeNeeds) -> Self {
        let mut e = Self {
            has_callbacks: h.c_callbacks,
            state_refs: vec![],
            callbacks: vec![],
            code: Vec::new(),
            rodata: Vec::new(),
            labels: HashMap::new(),
            rel32_fixups: Vec::new(),
            iat_fixups: Vec::new(),
            ext_imports: Vec::new(),
            ext_iat_fixups: Vec::new(),
            rodata_fixups: Vec::new(),
            strings: Vec::new(),
            yes_off: 0,
            no_off: 0,
            nl_off: 0,
            next_local: 0,
            vreg_count: 0,
            host_values: Vec::new(),
        };
        for (i, s) in program.strings.iter().enumerate() {
            let off = if h.strings.contains(&(i as u32)) {
                e.intern_str(s)
            } else {
                0
            };
            e.strings.push(off);
        }
        if h.bool_to_str {
            e.yes_off = e.intern_str("true");
            e.no_off = e.intern_str("false");
        }
        if h.print_str {
            e.nl_off = e.rodata.len();
            e.rodata.push(b'\n');
            e.rodata.resize(e.rodata.len().next_multiple_of(8), 0);
        }

        e
    }

    fn intern_str(&mut self, s: &str) -> usize {
        let off = self.rodata.len();
        self.rodata.extend((s.len() as u64).to_le_bytes());
        self.rodata.extend(s.as_bytes());
        self.rodata.push(0);
        self.rodata.resize(self.rodata.len().next_multiple_of(8), 0);
        off
    }

    fn local(&mut self) -> Label {
        let l = Label::Local(self.next_local);
        self.next_local += 1;
        l
    }

    fn bind(&mut self, label: Label) {
        self.labels.insert(label, self.code.len());
    }

    fn rex(&mut self, w: bool, r: Reg, b: Reg) {
        let byte =
            0x40 | (u8::from(w) << 3) | ((((r as u8) >> 3) & 1) << 2) | (((b as u8) >> 3) & 1);
        self.code.push(byte);
    }

    fn modrm(&mut self, mode: u8, reg: u8, rm: u8) {
        self.code.push((mode << 6) | ((reg & 7) << 3) | (rm & 7));
    }

    fn mov_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(true, src, dst);
        self.code.push(0x89);
        self.modrm(3, src as u8, dst as u8);
    }

    fn mov_imm64(&mut self, dst: Reg, imm: i64) {
        super::x86_64::emit_imm(&mut self.code, dst as u8, imm);
    }

    fn mov_rodata(&mut self, dst: Reg, rodata_offset: usize) {
        // LEA dst, [rip + disp32] (7 bytes, disp32 patched at code_offset)
        self.rex(true, dst, Rax);
        self.code.push(0x8d);
        self.modrm(0, dst as u8, 5);
        let off = self.code.len();
        self.code.extend([0u8; 4]);
        self.rodata_fixups.push(RodataFixup {
            code_offset: off,
            rodata_offset,
        });
    }

    // Code addresses stay RIP-relative because the image has no .reloc section.
    fn lea_label(&mut self, dst: Reg, label: Label) {
        self.rex(true, dst, Rax);
        self.code.push(0x8d);
        self.modrm(0, dst as u8, 5);
        self.rel32_fixups.push((self.code.len(), label));
        self.code.extend([0; 4]);
    }

    fn call_iat(&mut self, import: WinImport) {
        // CALL qword ptr [rip + disp32] (FF 15 disp32)
        self.code.extend([0xff, 0x15]);
        let off = self.code.len();
        self.code.extend([0u8; 4]);
        self.iat_fixups.push(IatFixup {
            code_offset: off,
            import,
        });
    }

    fn intern_ext_import(&mut self, dll: &str, symbol: &str) -> usize {
        if let Some(pos) = self
            .ext_imports
            .iter()
            .position(|e| e.dll == dll && e.symbol == symbol)
        {
            return pos;
        }
        let idx = self.ext_imports.len();
        self.ext_imports.push(ExtImport {
            dll: dll.to_string(),
            symbol: symbol.to_string(),
        });
        idx
    }

    fn call_ext_iat(&mut self, ext_idx: usize) {
        self.code.extend([0xff, 0x15]);
        let off = self.code.len();
        self.code.extend([0u8; 4]);
        self.ext_iat_fixups.push(ExtIatFixup {
            code_offset: off,
            ext_idx,
        });
    }

    fn push(&mut self, r: Reg) {
        if (r as u8) >= 8 {
            self.code.push(0x41);
        }
        self.code.push(0x50 + (r as u8 & 7));
    }

    fn pop(&mut self, r: Reg) {
        if (r as u8) >= 8 {
            self.code.push(0x41);
        }
        self.code.push(0x58 + (r as u8 & 7));
    }

    fn sub_rsp(&mut self, bytes: u32) {
        if bytes == 0 {
            return;
        }
        self.code.extend([0x48, 0x81, 0xec]);
        self.code.extend(bytes.to_le_bytes());
    }

    fn add_rsp(&mut self, bytes: u32) {
        if bytes == 0 {
            return;
        }
        self.code.extend([0x48, 0x81, 0xc4]);
        self.code.extend(bytes.to_le_bytes());
    }

    fn load_mem(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst, base);
        self.code.push(0x8b);
        self.modrm_disp(dst as u8, base, disp);
    }

    fn store_mem(&mut self, base: Reg, disp: i32, src: Reg) {
        self.rex(true, src, base);
        self.code.push(0x89);
        self.modrm_disp(src as u8, base, disp);
    }

    fn modrm_disp(&mut self, reg: u8, base: Reg, disp: i32) {
        let rm = base as u8 & 7;
        if disp == 0 && rm != 5 {
            self.modrm(0, reg, rm);
            if rm == 4 {
                self.code.push(0x24);
            }
        } else if (-128..=127).contains(&disp) {
            self.modrm(1, reg, rm);
            if rm == 4 {
                self.code.push(0x24);
            }
            self.code.push(disp as i8 as u8);
        } else {
            self.modrm(2, reg, rm);
            if rm == 4 {
                self.code.push(0x24);
            }
            self.code.extend(disp.to_le_bytes());
        }
    }

    fn add_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(true, src, dst);
        self.code.push(0x01);
        self.modrm(3, src as u8, dst as u8);
    }

    fn sub_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(true, src, dst);
        self.code.push(0x29);
        self.modrm(3, src as u8, dst as u8);
    }

    fn imul_rr(&mut self, dst: Reg, src: Reg) {
        self.rex(true, dst, src);
        self.code.extend([0x0f, 0xaf]);
        self.modrm(3, dst as u8, src as u8);
    }

    fn cmp_rr(&mut self, lhs: Reg, rhs: Reg) {
        self.rex(true, rhs, lhs);
        self.code.push(0x39);
        self.modrm(3, rhs as u8, lhs as u8);
    }

    fn test_rr(&mut self, r: Reg) {
        self.rex(true, r, r);
        self.code.push(0x85);
        self.modrm(3, r as u8, r as u8);
    }

    fn jmp(&mut self, label: Label) {
        self.code.push(0xe9);
        let off = self.code.len();
        self.code.extend([0u8; 4]);
        self.rel32_fixups.push((off, label));
    }

    fn jcc(&mut self, cc: u8, label: Label) {
        self.code.extend([0x0f, cc]);
        let off = self.code.len();
        self.code.extend([0u8; 4]);
        self.rel32_fixups.push((off, label));
    }

    fn call_label(&mut self, label: Label) {
        self.code.push(0xe8);
        let off = self.code.len();
        self.code.extend([0u8; 4]);
        self.rel32_fixups.push((off, label));
    }

    fn vreg_off(&self, v: VReg) -> i32 {
        -((v.0 as i32 + 1) * 8)
    }

    fn slot_off(&self, s: SlotId) -> i32 {
        -(((self.vreg_count + s.0 as usize) as i32 + 1) * 8)
    }

    fn load_vreg(&mut self, dst: Reg, v: VReg) {
        self.load_mem(dst, Rbp, self.vreg_off(v));
    }

    fn store_vreg(&mut self, v: VReg, src: Reg) {
        self.store_mem(Rbp, self.vreg_off(v), src);
    }

    fn emit_program(&mut self, program: &IrProgram, h: &RuntimeNeeds) -> Result<(), String> {
        let entry = program
            .entry
            .ok_or_else(|| "PE64 compilation requires an entry function".to_string())?;

        // Entry point `_start` (Windows x64 ABI: stack misaligned by 8 on entry from kernel).
        // Reserve 40 bytes (32-byte shadow space + 8-byte alignment) before Win32 calls.
        self.sub_rsp(40);
        if h.print_str || h.print_int {
            // R15 = GetStdHandle(STD_OUTPUT_HANDLE = -11)
            self.mov_imm64(Rcx, -11);
            self.call_iat(WinImport::GetStdHandle);
            self.mov_rr(R15, Rax);
        }
        if h.alloc {
            // R12 = VirtualAlloc(NULL, 1 MiB, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)
            self.mov_imm64(Rcx, 0);
            self.mov_imm64(Rdx, 1 << 20);
            self.mov_imm64(R8, 0x3000);
            self.mov_imm64(R9, 0x04);
            self.call_iat(WinImport::VirtualAlloc);
            self.mov_rr(R12, Rax);
            self.mov_rr(R13, Rax);
            self.mov_imm64(Rcx, 1 << 20);
            self.add_rr(R13, Rcx);
            if h.host_std {
                // Pin the first allocation across heap chunk changes. VirtualAlloc
                // zeroes the two pipe handles. Preserve stdout in the third slot.
                self.store_mem(R12, 16, R15);
                self.mov_rr(R15, R12);
                self.lea(R12, R12, 24);
            }
        }
        self.callback_state(true);
        // Call Clarity entry function (internal ABI: args on stack right-to-left, return in Rax).
        self.call_label(Label::Func(entry));
        // An Int entry result is the process exit status.
        if program.func(entry).return_type == IrType::Int {
            self.mov_rr(Rcx, Rax);
        } else {
            self.mov_imm64(Rcx, 0);
        }
        self.call_iat(WinImport::ExitProcess);
        self.code.push(0xcc);

        for func in program
            .functions
            .iter()
            .filter(|f| h.functions.contains(&f.id))
        {
            self.emit_function(func)?;
        }
        self.emit_callbacks();
        self.emit_helpers(h);
        self.resolve_fixups()?;
        Ok(())
    }

    fn callback_state(&mut self, save: bool) {
        if !self.has_callbacks {
            return;
        }
        self.code.extend([0x4c, 0x8d, 0x15]); // lea r10,[rip+state]
        self.state_refs.push(self.code.len());
        self.code.extend([0; 4]);
        for (off, r) in [(0, R12), (8, R13), (16, R15)] {
            if save {
                self.store_mem(R10, off, r);
            } else {
                self.load_mem(r, R10, off);
            }
        }
    }

    fn c_scalar(&mut self, ty: &C, encode: bool) {
        match ty {
            // C leaves the upper half of a 32-bit integer register undefined.
            C::Int32 if !encode => self.code.extend([0x48, 0x63, 0xc0]), // movsxd rax, eax
            C::Bool => self
                .code
                .extend([0x84, 0xc0, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0]),
            C::Str => {
                self.mov_rr(Rcx, Rax);
                self.call_label(Label::Helper(if encode {
                    PeHelper::StrToCstr
                } else {
                    PeHelper::FromCstr
                }));
            }
            _ => {}
        }
    }

    // RSI points to the Clarity record, RDI to the outer C buffer. Both
    // survive Alloc and the string conversion helpers.
    fn c_fields(&mut self, fields: &[C], base: i32, encode: bool) {
        let layout = c_struct_layout(fields, 8);
        for (i, (ty, offset)) in fields.iter().zip(layout.offsets).enumerate() {
            let at = base + offset as i32;
            let slot = i as i32 * 8;
            if let C::Struct(child) = ty {
                self.push(Rsi);
                self.sub_rsp(8);
                if encode {
                    self.load_mem(Rsi, Rsi, slot);
                } else {
                    self.alloc_c_record(child);
                    self.store_mem(Rsi, slot, Rax);
                    self.mov_rr(Rsi, Rax);
                }
                self.c_fields(child, at, encode);
                self.add_rsp(8);
                self.pop(Rsi);
            } else if encode {
                self.load_mem(Rax, Rsi, slot);
                self.c_scalar(ty, true);
                match ty {
                    C::Bool | C::Int32 => {
                        self.code.push(if *ty == C::Bool { 0x88 } else { 0x89 });
                        self.modrm_disp(0, Rdi, at); // mov [rdi + at], al or eax
                    }
                    _ => self.store_mem(Rdi, at, Rax),
                }
            } else {
                match ty {
                    C::Bool => {
                        self.code.extend([0x0f, 0xb6]);
                        self.modrm_disp(0, Rdi, at);
                    }
                    C::Int32 => {
                        self.code.push(0x8b); // c_scalar sign-extends eax
                        self.modrm_disp(0, Rdi, at);
                    }
                    _ => self.load_mem(Rax, Rdi, at),
                }
                self.c_scalar(ty, false);
                self.store_mem(Rsi, slot, Rax);
            }
        }
    }

    fn alloc_c_record(&mut self, fields: &[C]) {
        self.mov_imm64(Rcx, fields.len().max(1) as i64 * 8);
        self.call_label(Label::Helper(PeHelper::Alloc));
    }

    // RAX holds the value. RDI supplies the destination for indirect results.
    fn encode_c(&mut self, ty: &C) {
        let C::Struct(fields) = ty else {
            self.c_scalar(ty, true);
            return;
        };
        let indirect = indirect_struct(ty);
        if !indirect {
            self.sub_rsp(16);
            self.mov_rr(Rdi, Rsp);
        }
        self.mov_rr(Rsi, Rax);
        self.push(Rdi);
        self.mov_imm64(
            Rcx,
            if indirect {
                ty.size_align(8).0 as i64
            } else {
                8
            },
        );
        self.code.extend([0x31, 0xc0, 0xf3, 0xaa]); // rep stosb
        self.pop(Rdi);
        self.c_fields(fields, 0, true);
        if indirect {
            self.mov_rr(Rax, Rdi);
        } else {
            self.load_mem(Rax, Rsp, 0);
            self.add_rsp(16);
        }
    }

    fn decode_c(&mut self, ty: &C) {
        let C::Struct(fields) = ty else {
            self.c_scalar(ty, false);
            return;
        };
        let indirect = indirect_struct(ty);
        if indirect {
            self.mov_rr(Rdi, Rax);
        } else {
            self.sub_rsp(16);
            self.store_mem(Rsp, 0, Rax);
            self.mov_rr(Rdi, Rsp);
        }
        self.alloc_c_record(fields);
        self.mov_rr(Rsi, Rax);
        self.c_fields(fields, 0, false);
        self.mov_rr(Rax, Rsi);
        if !indirect {
            self.add_rsp(16);
        }
    }

    fn float_slot(&mut self, i: usize, to_xmm: bool) {
        self.code.extend([
            0x66,
            0x48,
            0x0f,
            if to_xmm { 0x6e } else { 0x7e },
            0xc0 | (i as u8) << 3,
        ]);
    }

    fn emit_c_call(
        &mut self,
        import: usize,
        args: &[VReg],
        params: &[C],
        ret: &C,
        variadic_fixed: Option<usize>,
    ) {
        let shift = usize::from(indirect_struct(ret));
        let slots = args.len() + shift;
        // Stage values directly in the home and stack argument slots.
        let mut frame = (slots.max(4) * 8).next_multiple_of(16);
        let mut reserve = |ty: &C| {
            let offset = frame as i32;
            if indirect_struct(ty) {
                frame += ty.size_align(8).0.max(1).next_multiple_of(16);
            }
            offset
        };
        let result = reserve(ret);
        let copies: Vec<_> = params.iter().map(reserve).collect();
        self.push(Rbx);
        self.mov_rr(Rbx, Rsp);
        self.code.extend([0x48, 0x83, 0xe4, 0xf0]);
        self.sub_rsp(frame as u32);
        if shift != 0 {
            self.lea(Rax, Rsp, result);
            self.store_mem(Rsp, 0, Rax);
        }
        for (i, (&arg, ty)) in args.iter().zip(params).enumerate() {
            self.load_vreg(Rax, arg);
            if indirect_struct(ty) {
                self.lea(Rdi, Rsp, copies[i]);
            }
            self.encode_c(ty);
            self.store_mem(Rsp, ((i + shift) * 8) as i32, Rax);
        }
        for (i, &reg) in WIN_ARGS.iter().take(slots).enumerate() {
            if i >= shift && params[i - shift] == C::Float {
                self.load_mem(Rax, Rsp, i as i32 * 8);
                self.float_slot(i, true);
                if variadic_fixed.is_some_and(|fixed| i - shift >= fixed) {
                    self.mov_rr(reg, Rax);
                }
            } else {
                self.load_mem(reg, Rsp, i as i32 * 8);
            }
        }
        self.callback_state(true);
        self.call_ext_iat(import);
        self.callback_state(false);
        if shift != 0 {
            self.lea(Rax, Rsp, result);
        }
        if *ret == C::Float {
            self.float_slot(0, false);
        }
        self.decode_c(ret);
        self.mov_rr(Rsp, Rbx);
        self.pop(Rbx);
    }

    fn callback_xmms(&mut self, save: bool) {
        for i in 6..16 {
            self.code.push(0xf3);
            if i >= 8 {
                self.code.push(0x44);
            }
            self.code.extend([0x0f, if save { 0x7f } else { 0x6f }]);
            self.modrm_disp(i, Rsp, i32::from(i - 6) * 16);
        }
    }

    fn emit_callbacks(&mut self) {
        for (func, params, ret, label) in self.callbacks.clone() {
            self.bind(label);
            self.push(Rbp);
            self.mov_rr(Rbp, Rsp);
            let saved = [Rbx, Rdi, Rsi, R12, R13, R14, R15];
            for r in saved {
                self.push(r);
            }
            self.sub_rsp(168);
            self.callback_xmms(true);
            let shift = usize::from(indirect_struct(&ret));
            // Spill incoming registers into the caller-provided home space.
            for (i, &r) in WIN_ARGS.iter().take(params.len() + shift).enumerate() {
                let off = 16 + i as i32 * 8;
                if i >= shift && params[i - shift] == C::Float {
                    self.float_slot(i, false);
                    self.store_mem(Rbp, off, Rax);
                } else {
                    self.store_mem(Rbp, off, r);
                }
            }
            self.callback_state(false);
            let bytes = (params.len() * 8).next_multiple_of(16) as u32;
            self.sub_rsp(bytes);
            for (i, ty) in params.iter().enumerate() {
                self.load_mem(Rax, Rbp, 16 + (i + shift) as i32 * 8);
                self.decode_c(ty);
                self.store_mem(Rsp, i as i32 * 8, Rax);
            }
            self.call_label(Label::Func(func));
            self.add_rsp(bytes);
            if shift != 0 {
                self.load_mem(Rdi, Rbp, 16);
            }
            self.encode_c(&ret);
            if ret == C::Float {
                self.float_slot(0, true);
            }
            self.callback_state(true);
            self.callback_xmms(false);
            self.add_rsp(168);
            for r in saved.into_iter().rev() {
                self.pop(r);
            }
            self.pop(Rbp);
            self.code.push(0xc3);
        }
    }

    fn emit_function(&mut self, f: &IrFunction) -> Result<(), String> {
        self.bind(Label::Func(f.id));
        self.vreg_count = f.vreg_types.len();
        let slots_total = self.vreg_count + f.slots.len() + 2;
        let frame_bytes = ((slots_total * 8).next_multiple_of(16)) as u32;

        self.push(Rbp);
        self.mov_rr(Rbp, Rsp);
        self.sub_rsp(frame_bytes);

        // Internal stack-passing calling convention: caller pushes args in reverse order
        // so arg i lives at [rbp + 16 + i * 8].
        for (i, &pv) in f.param_vregs.iter().enumerate() {
            self.load_mem(Rax, Rbp, 16 + (i as i32) * 8);
            self.store_vreg(pv, Rax);
        }

        let uses = use_counts(f);
        for block in &f.blocks {
            self.bind(Label::Block(f.id, block.id));
            let mut code = block.insts.as_slice();
            while let Some((inst, rest)) = code.split_first() {
                if let Some(val) = fused_print_int(code, &uses) {
                    self.load_vreg(Rcx, val);
                    self.call_label(Label::Helper(PeHelper::PrintInt));
                    code = &code[2..];
                } else {
                    if !matches!(inst,IrInst::ConstStr{dst,..} if uses[dst.0 as usize]==0) {
                        self.emit_inst(f, inst)?;
                    }
                    code = rest;
                }
            }
            match &block.term {
                IrTerminator::Jump(next) => self.jmp(Label::Block(f.id, *next)),
                IrTerminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    self.load_vreg(Rax, *cond);
                    self.test_rr(Rax);
                    self.jcc(0x85, Label::Block(f.id, *then_bb)); // jnz
                    self.jmp(Label::Block(f.id, *else_bb));
                }
                IrTerminator::Return(val) => {
                    if let Some(v) = val {
                        self.load_vreg(Rax, *v);
                    } else {
                        self.mov_imm64(Rax, 0);
                    }
                    self.mov_rr(Rsp, Rbp);
                    self.pop(Rbp);
                    self.code.push(0xc3);
                }
                IrTerminator::Trap(_) => {
                    self.jmp(Label::Helper(PeHelper::Trap));
                }
            }
        }
        Ok(())
    }

    fn emit_inst(&mut self, f: &IrFunction, inst: &IrInst) -> Result<(), String> {
        match inst {
            IrInst::ConstInt { dst, value } => {
                self.mov_imm64(Rax, *value);
                self.store_vreg(*dst, Rax);
            }
            IrInst::ConstFloat { dst, bits } => {
                self.mov_imm64(Rax, *bits as i64);
                self.store_vreg(*dst, Rax);
            }
            IrInst::ConstBool { dst, value } => {
                self.mov_imm64(Rax, i64::from(*value));
                self.store_vreg(*dst, Rax);
            }
            IrInst::ConstStr { dst, str_id } => {
                let off = *self
                    .strings
                    .get(*str_id as usize)
                    .ok_or_else(|| format!("PE64: unknown string id {}", str_id))?;
                self.mov_rodata(Rax, off);
                self.store_vreg(*dst, Rax);
            }
            IrInst::Copy { dst, src }
            | IrInst::BitcastFloatToInt { dst, src }
            | IrInst::BitcastIntToFloat { dst, src } => {
                self.load_vreg(Rax, *src);
                self.store_vreg(*dst, Rax);
            }
            IrInst::Select {
                dst,
                cond,
                then_val,
                else_val,
            } => {
                self.load_vreg(Rdx, *cond);
                self.load_vreg(Rcx, *then_val);
                self.load_vreg(Rax, *else_val);
                self.test_rr(Rdx);
                self.code.extend([0x48, 0x0f, 0x45, 0xc1]); // cmovne rax, rcx
                self.store_vreg(*dst, Rax);
            }
            IrInst::LoadSlot { dst, slot } => {
                self.load_mem(Rax, Rbp, self.slot_off(*slot));
                self.store_vreg(*dst, Rax);
            }
            IrInst::StoreSlot { slot, val } => {
                self.load_vreg(Rax, *val);
                self.store_mem(Rbp, self.slot_off(*slot), Rax);
            }
            IrInst::BinOp { dst, op, lhs, rhs } => {
                let is_str = f.vreg_types.get(lhs.0 as usize) == Some(&IrType::Str);
                let is_float = f.vreg_types.get(lhs.0 as usize) == Some(&IrType::Float);
                if is_str && matches!(op, IrBinOp::Eq | IrBinOp::Neq) {
                    self.load_vreg(Rcx, *lhs);
                    self.load_vreg(Rdx, *rhs);
                    self.call_label(Label::Helper(PeHelper::StrEq));
                    if *op == IrBinOp::Neq {
                        self.code.extend([0x48, 0x83, 0xf0, 0x01]); // xor rax, 1
                    }
                    self.store_vreg(*dst, Rax);
                    return Ok(());
                }
                if is_float {
                    self.load_vreg(Rax, *lhs);
                    self.load_vreg(Rcx, *rhs);
                    self.code.extend([0x66, 0x48, 0x0f, 0x6e, 0xc0]); // movq xmm0, rax
                    self.code.extend([0x66, 0x48, 0x0f, 0x6e, 0xc9]); // movq xmm1, rcx
                    match op {
                        IrBinOp::Add => {
                            self.code.extend([0xf2, 0x0f, 0x58, 0xc1]); // addsd xmm0, xmm1
                            self.code.extend([0x66, 0x48, 0x0f, 0x7e, 0xc0]); // movq rax, xmm0
                        }
                        IrBinOp::Sub => {
                            self.code.extend([0xf2, 0x0f, 0x5c, 0xc1]); // subsd xmm0, xmm1
                            self.code.extend([0x66, 0x48, 0x0f, 0x7e, 0xc0]); // movq rax, xmm0
                        }
                        IrBinOp::Mul => {
                            self.code.extend([0xf2, 0x0f, 0x59, 0xc1]); // mulsd xmm0, xmm1
                            self.code.extend([0x66, 0x48, 0x0f, 0x7e, 0xc0]); // movq rax, xmm0
                        }
                        IrBinOp::Div => {
                            self.code.extend([0xf2, 0x0f, 0x5e, 0xc1]); // divsd xmm0, xmm1
                            self.code.extend([0x66, 0x48, 0x0f, 0x7e, 0xc0]); // movq rax, xmm0
                        }
                        IrBinOp::Eq => {
                            self.code.extend([0x66, 0x0f, 0x2e, 0xc1]); // ucomisd xmm0, xmm1
                            self.code.extend([0x0f, 0x94, 0xc0]); // sete al
                            self.code.extend([0x0f, 0x9b, 0xc1]); // setnp cl
                            self.code.extend([0x20, 0xc8]); // and al, cl
                            self.code.extend([0x48, 0x0f, 0xb6, 0xc0]); // movzx rax, al
                        }
                        IrBinOp::Neq => {
                            self.code.extend([0x66, 0x0f, 0x2e, 0xc1]); // ucomisd xmm0, xmm1
                            self.code.extend([0x0f, 0x95, 0xc0]); // setne al
                            self.code.extend([0x0f, 0x9a, 0xc1]); // setp cl
                            self.code.extend([0x08, 0xc8]); // or al, cl
                            self.code.extend([0x48, 0x0f, 0xb6, 0xc0]); // movzx rax, al
                        }
                        IrBinOp::Gt | IrBinOp::Gte => {
                            self.code.extend([0x66, 0x0f, 0x2e, 0xc1]); // ucomisd xmm0, xmm1
                            let setcc = if *op == IrBinOp::Gt { 0x97 } else { 0x93 }; // seta / setae
                            self.code.extend([0x0f, setcc, 0xc0]);
                            self.code.extend([0x48, 0x0f, 0xb6, 0xc0]);
                        }
                        IrBinOp::Lt | IrBinOp::Lte => {
                            self.code.extend([0x66, 0x0f, 0x2e, 0xc8]); // ucomisd xmm1, xmm0
                            let setcc = if *op == IrBinOp::Lt { 0x97 } else { 0x93 }; // seta / setae
                            self.code.extend([0x0f, setcc, 0xc0]);
                            self.code.extend([0x48, 0x0f, 0xb6, 0xc0]);
                        }
                        _ => {}
                    }
                    self.store_vreg(*dst, Rax);
                    return Ok(());
                }
                self.load_vreg(Rax, *lhs);
                self.load_vreg(Rcx, *rhs);
                match op {
                    IrBinOp::Add => self.add_rr(Rax, Rcx),
                    IrBinOp::Sub => self.sub_rr(Rax, Rcx),
                    IrBinOp::Mul => self.imul_rr(Rax, Rcx),
                    IrBinOp::Div | IrBinOp::Mod => {
                        self.code.extend([0x48, 0x99]); // cqo
                        self.code.extend([0x48, 0xf7, 0xf9]); // idiv rcx
                        if *op == IrBinOp::Mod {
                            self.mov_rr(Rax, Rdx);
                        }
                    }
                    IrBinOp::And => {
                        self.code.extend([0x48, 0x21, 0xc8]); // and rax, rcx
                    }
                    IrBinOp::Or => {
                        self.code.extend([0x48, 0x09, 0xc8]); // or rax, rcx
                    }
                    IrBinOp::Eq
                    | IrBinOp::Neq
                    | IrBinOp::Lt
                    | IrBinOp::Lte
                    | IrBinOp::Gt
                    | IrBinOp::Gte => {
                        self.cmp_rr(Rax, Rcx);
                        let setcc = match op {
                            IrBinOp::Eq => 0x94,
                            IrBinOp::Neq => 0x95,
                            IrBinOp::Lt => 0x9c,
                            IrBinOp::Lte => 0x9e,
                            IrBinOp::Gt => 0x9f,
                            IrBinOp::Gte => 0x9d,
                            _ => unreachable!(),
                        };
                        self.code.extend([0x0f, setcc, 0xc0]); // setcc al
                        self.code.extend([0x48, 0x0f, 0xb6, 0xc0]); // movzx rax, al
                    }
                }
                self.store_vreg(*dst, Rax);
            }
            IrInst::UnaryOp { dst, op, src } => {
                self.load_vreg(Rax, *src);
                let is_float = f.vreg_types.get(src.0 as usize) == Some(&IrType::Float);
                match op {
                    IrUnaryOp::Neg if is_float => {
                        self.mov_imm64(Rcx, i64::MIN);
                        self.code.extend([0x48, 0x31, 0xc8]); // xor rax, rcx
                    }
                    IrUnaryOp::Neg => self.code.extend([0x48, 0xf7, 0xd8]), // neg rax
                    IrUnaryOp::Not => {
                        self.test_rr(Rax);
                        self.code.extend([0x0f, 0x94, 0xc0]); // sete al
                        self.code.extend([0x48, 0x0f, 0xb6, 0xc0]); // movzx rax, al
                    }
                }
                self.store_vreg(*dst, Rax);
            }
            IrInst::Clamp {
                dst,
                val,
                low,
                high,
            } => {
                self.load_vreg(Rax, *val);
                self.load_vreg(Rcx, *low);
                self.load_vreg(Rdx, *high);
                self.cmp_rr(Rax, Rcx);
                self.code.extend([0x48, 0x0f, 0x4c, 0xc1]); // cmovl rax, rcx
                self.cmp_rr(Rax, Rdx);
                self.code.extend([0x48, 0x0f, 0x4f, 0xc2]); // cmovg rax, rdx
                self.store_vreg(*dst, Rax);
            }
            IrInst::PercentRound {
                dst,
                val,
                rate,
                subtract,
            } => {
                self.load_vreg(Rcx, *val);
                self.load_vreg(Rdx, *rate);
                self.mov_imm64(R8, i64::from(*subtract));
                self.call_label(Label::Helper(PeHelper::Percent));
                self.store_vreg(*dst, Rax);
            }
            IrInst::AssertNonZero { val, .. } => {
                self.load_vreg(Rax, *val);
                self.test_rr(Rax);
                self.jcc(0x84, Label::Helper(PeHelper::Trap)); // jz trap
            }
            IrInst::AssertInBounds { list, idx, .. } => {
                self.load_vreg(Rax, *list);
                self.load_mem(Rax, Rax, 0);
                self.load_vreg(Rcx, *idx);
                self.cmp_rr(Rcx, Rax);
                self.jcc(0x83, Label::Helper(PeHelper::Trap)); // jae trap (unsigned)
            }
            IrInst::IntToStr { dst, val } => {
                self.load_vreg(Rcx, *val);
                self.call_label(Label::Helper(PeHelper::IntToStr));
                self.store_vreg(*dst, Rax);
            }
            IrInst::FloatToStr { dst, val } => {
                self.load_vreg(Rcx, *val);
                self.call_label(Label::Helper(PeHelper::FloatToStr));
                self.store_vreg(*dst, Rax);
            }
            IrInst::BoolToStr { dst, val } => {
                self.load_vreg(Rcx, *val);
                self.call_label(Label::Helper(PeHelper::BoolToStr));
                self.store_vreg(*dst, Rax);
            }
            IrInst::StrConcat { dst, lhs, rhs } => {
                self.load_vreg(Rcx, *lhs);
                self.load_vreg(Rdx, *rhs);
                self.call_label(Label::Helper(PeHelper::Concat));
                self.store_vreg(*dst, Rax);
            }
            IrInst::StrContains {
                dst,
                haystack,
                needle,
            } => {
                self.load_vreg(Rcx, *haystack);
                self.load_vreg(Rdx, *needle);
                self.call_label(Label::Helper(PeHelper::StrContains));
                self.store_vreg(*dst, Rax);
            }
            IrInst::Print { val } => {
                self.load_vreg(Rcx, *val);
                self.call_label(Label::Helper(PeHelper::PrintStr));
            }
            IrInst::FileRead { dst, path } => {
                self.load_vreg(Rcx, *path);
                self.call_label(Label::Helper(PeHelper::FileRead));
                self.store_vreg(*dst, Rax);
            }
            IrInst::FileWrite { path, content } => {
                self.load_vreg(Rcx, *path);
                self.load_vreg(Rdx, *content);
                self.call_label(Label::Helper(PeHelper::FileWrite));
            }
            IrInst::ClockMs { dst } => {
                self.call_label(Label::Helper(PeHelper::ClockMs));
                self.store_vreg(*dst, Rax);
            }
            IrInst::TcpServeHttpOnce { dst, port, body } => {
                self.load_vreg(Rcx, *port);
                self.load_vreg(Rdx, *body);
                self.call_label(Label::Helper(PeHelper::ServeHttp));
                self.store_vreg(*dst, Rax);
            }
            IrInst::AllocRecord { dst, fields } => {
                let size = (fields.len().max(1) * 8) as i64;
                self.mov_imm64(Rcx, size);
                self.call_label(Label::Helper(PeHelper::Alloc));
                self.store_vreg(*dst, Rax);
                for (i, &fv) in fields.iter().enumerate() {
                    self.load_vreg(Rcx, fv);
                    self.load_vreg(Rdx, *dst);
                    self.store_mem(Rdx, (i as i32) * 8, Rcx);
                }
            }
            IrInst::LoadField {
                dst,
                ptr,
                field_idx,
            } => {
                self.load_vreg(Rax, *ptr);
                self.load_mem(Rax, Rax, (*field_idx as i32) * 8);
                self.store_vreg(*dst, Rax);
            }
            IrInst::ListNew { dst, elems } => {
                self.mov_imm64(Rcx, elems.len() as i64);
                self.call_label(Label::Helper(PeHelper::ListNew));
                self.store_vreg(*dst, Rax);
                self.load_mem(Rdx, Rax, 16);
                for (i, &ev) in elems.iter().enumerate() {
                    self.load_vreg(Rcx, ev);
                    self.store_mem(Rdx, (i as i32) * 8, Rcx);
                }
            }
            IrInst::ListLen { dst, list } => {
                self.load_vreg(Rax, *list);
                self.load_mem(Rax, Rax, 0);
                self.store_vreg(*dst, Rax);
            }
            IrInst::ListAppend { list, val } => {
                self.load_vreg(Rcx, *list);
                self.load_vreg(Rdx, *val);
                self.call_label(Label::Helper(PeHelper::ListAppend));
            }
            IrInst::ListGetOrDefault {
                dst,
                list,
                idx,
                default,
            } => {
                self.load_vreg(Rcx, *list);
                self.load_vreg(Rdx, *idx);
                self.load_vreg(R8, *default);
                self.call_label(Label::Helper(PeHelper::ListGet));
                self.store_vreg(*dst, Rax);
            }
            IrInst::ListTake { dst, list, count } => {
                self.load_vreg(Rcx, *list);
                self.load_vreg(Rdx, *count);
                self.call_label(Label::Helper(PeHelper::ListTake));
                self.store_vreg(*dst, Rax);
            }
            IrInst::ListSum {
                dst,
                list,
                is_float,
                ..
            } => {
                self.load_vreg(Rdx, *list);
                self.load_mem(Rcx, Rdx, 0); // len
                self.load_mem(Rdx, Rdx, 16); // data ptr
                if *is_float {
                    self.code.extend([0x66, 0x0f, 0xef, 0xc0]); // pxor xmm0, xmm0
                } else {
                    self.code.extend([0x48, 0x31, 0xc0]); // xor rax, rax
                }
                let lp = self.local();
                let done = self.local();
                self.bind(lp);
                self.test_rr(Rcx);
                self.jcc(0x8e, done); // jle done
                if *is_float {
                    self.code.extend([0xf2, 0x0f, 0x58, 0x02]); // addsd xmm0, [rdx]
                } else {
                    self.code.extend([0x48, 0x03, 0x02]); // add rax, [rdx]
                }
                self.code.extend([0x48, 0x83, 0xc2, 0x08]); // add rdx, 8
                self.code.extend([0x48, 0xff, 0xc9]); // dec rcx
                self.jmp(lp);
                self.bind(done);
                if *is_float {
                    self.code.extend([0x66, 0x48, 0x0f, 0x7e, 0xc0]); // movq rax, xmm0
                }
                self.store_vreg(*dst, Rax);
            }
            IrInst::ModLinearSum {
                dst,
                init,
                mul,
                add,
                modulus,
                steps,
            } => {
                self.code.extend([0x56, 0x57]); // preserve Win64 RSI and RDI
                self.load_vreg(Rsi, *init);
                self.load_vreg(Rcx, *steps);
                self.code
                    .extend(super::x86_64::integer_sum_code(super::x86_64::Recurrence {
                        mul: *mul,
                        add: *add,
                        modulus: *modulus,
                    }));
                self.code.extend([0x5f, 0x5e]);
                self.store_vreg(*dst, Rax);
            }
            IrInst::AllocCap { dst, methods } => {
                self.mov_imm64(Rcx, (methods.len().max(1) * 16) as i64);
                self.call_label(Label::Helper(PeHelper::Alloc));
                self.store_vreg(*dst, Rax);
                for (i, (fid, captures)) in methods.iter().enumerate() {
                    self.mov_imm64(Rcx, (captures.len().max(1) * 8) as i64);
                    self.call_label(Label::Helper(PeHelper::Alloc));
                    self.mov_rr(R14, Rax);
                    for (ci, &cv) in captures.iter().enumerate() {
                        self.load_vreg(Rcx, cv);
                        self.store_mem(R14, (ci as i32) * 8, Rcx);
                    }
                    self.load_vreg(Rdx, *dst);
                    self.store_mem(Rdx, (i as i32) * 16 + 8, R14);
                    self.lea_label(Rcx, Label::Func(*fid));
                    self.store_mem(Rdx, (i as i32) * 16, Rcx);
                }
            }
            IrInst::Call { dst, func, args } => {
                let pad = if args.len() % 2 == 1 { 8 } else { 0 };
                if pad != 0 {
                    self.sub_rsp(pad);
                }
                for &arg in args.iter().rev() {
                    self.load_vreg(Rax, arg);
                    self.push(Rax);
                }
                self.call_label(Label::Func(*func));
                self.add_rsp((args.len() * 8) as u32 + pad);
                if let Some(d) = dst {
                    self.store_vreg(*d, Rax);
                }
            }
            IrInst::CallCap {
                dst,
                cap,
                method_idx,
                args,
            } => {
                let total_args = args.len() + 1;
                let pad = if total_args % 2 == 1 { 8 } else { 0 };
                if pad != 0 {
                    self.sub_rsp(pad);
                }
                for &arg in args.iter().rev() {
                    self.load_vreg(Rax, arg);
                    self.push(Rax);
                }
                self.load_vreg(R10, *cap);
                self.load_mem(Rax, R10, (*method_idx as i32) * 16 + 8);
                self.push(Rax);
                self.load_mem(R10, R10, (*method_idx as i32) * 16);
                self.code.extend([0x41, 0xff, 0xd2]); // call r10
                self.add_rsp((total_args * 8) as u32 + pad);
                if let Some(d) = dst {
                    self.store_vreg(*d, Rax);
                }
            }
            IrInst::CCall {
                dst,
                library,
                symbol,
                arg_types,
                ret_type,
                c_arg_types,
                c_ret_type,
                args,
                variadic_fixed,
            } => {
                let params = resolve_c_arg_types(arg_types, c_arg_types);
                let ret = resolve_c_ret_type(*ret_type, c_ret_type.as_ref());
                if params.len() != args.len() || params.contains(&C::Void) {
                    return Err("invalid C import arguments".into());
                }
                let import = self.intern_ext_import(library, symbol);
                self.emit_c_call(import, args, &params, &ret, *variadic_fixed);
                if let Some(d) = dst {
                    self.store_vreg(*d, Rax);
                }
            }
            IrInst::CCallbackPtr {
                dst,
                func,
                param_types,
                ret_type,
            } => {
                let label = if let Some(entry) = self
                    .callbacks
                    .iter()
                    .find(|(f, p, r, _)| f == func && p == param_types && r == ret_type)
                {
                    entry.3
                } else {
                    let label = self.local();
                    self.callbacks
                        .push((*func, param_types.clone(), ret_type.clone(), label));
                    label
                };
                self.lea_label(Rax, label);
                self.store_vreg(*dst, Rax);
            }
            IrInst::HostStdCall {
                module,
                func,
                arg_kinds,
                ret_kind,
                args,
                dst,
            } => {
                if args.len() != arg_kinds.len() || args.len() > 255 {
                    return Err("invalid host argument count".into());
                }
                // Internal callers push a variable number of arguments.
                self.push(Rbx);
                self.mov_rr(Rbx, Rsp);
                self.code.extend([0x48, 0x83, 0xe4, 0xf0]); // and rsp,-16
                self.sub_rsp(32);
                self.call_label(Label::Helper(PeHelper::HostEnsure));
                let start = self.rodata.len();
                self.rodata
                    .extend(host_header(module, func, *ret_kind, args.len() as u8));
                self.mov_rodata(Rcx, start);
                self.mov_imm64(Rdx, (self.rodata.len() - start) as i64);
                self.call_label(Label::Helper(PeHelper::HostRaw(false)));
                for (&v, &kind) in args.iter().zip(arg_kinds) {
                    self.mov_imm64(Rcx, kind as i64);
                    self.host_scalar(false, 1);
                    self.load_vreg(Rcx, v);
                    self.host_value(false, kind);
                }
                self.host_scalar(true, 1);
                self.test_rr(Rax);
                self.jcc(0x85, Label::Helper(PeHelper::HostError));
                self.host_value(true, *ret_kind);
                self.mov_rr(Rsp, Rbx);
                self.pop(Rbx);
                if let Some(d) = dst {
                    self.store_vreg(*d, Rax);
                }
            }
            IrInst::ListGet { dst, list, idx } => {
                self.load_vreg(Rdx, *list);
                self.load_mem(Rdx, Rdx, 16);
                self.load_vreg(Rcx, *idx);
                self.code.extend([0x48, 0x8b, 0x04, 0xca]);
                self.store_vreg(*dst, Rax);
            }
            IrInst::ListSet { list, idx, val } => {
                self.load_vreg(Rdx, *list);
                self.load_mem(Rdx, Rdx, 16);
                self.load_vreg(Rcx, *idx);
                self.load_vreg(Rax, *val);
                self.code.extend([0x48, 0x89, 0x04, 0xca]);
            }
            IrInst::ListDot { .. }
            | IrInst::ListWeightedSum { .. }
            | IrInst::MatMulSum { .. }
            | IrInst::SimdFloatBatch { .. }
            | IrInst::CoupledModSum { .. } => return Err("unexpanded scalar kernel".into()),
            IrInst::MapLen { dst, map } => {
                self.load_vreg(Rax, *map);
                self.load_mem(Rax, Rax, 0);
                self.store_vreg(*dst, Rax);
            }
            IrInst::MapNew { dst, key_is_str } => {
                self.mov_imm64(Rcx, 0);
                self.call_label(Label::Helper(PeHelper::Map(*key_is_str)));
                self.store_vreg(*dst, Rax);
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
                self.load_vreg(Rdi, *map);
                self.load_vreg(Rsi, *key);
                let op = match inst {
                    IrInst::MapSet { val, .. } => {
                        self.load_vreg(Rdx, *val);
                        1
                    }
                    IrInst::MapGetOrDefault { default, .. } => {
                        self.load_vreg(Rdx, *default);
                        2
                    }
                    IrInst::MapHas { .. } => 3,
                    _ => 4,
                };
                self.mov_imm64(Rcx, op);
                self.call_label(Label::Helper(PeHelper::Map(*key_is_str)));
                if let Some(dst) = inst.dst() {
                    self.store_vreg(dst, Rax);
                }
            }
            IrInst::CMemRead { dst, ptr, width } => {
                self.load_vreg(Rcx, *ptr);
                match width {
                    CMemWidth::I64 | CMemWidth::F64 => self.code.extend([0x48, 0x8b, 0x01]),
                    CMemWidth::U8 => self.code.extend([0x0f, 0xb6, 0x01]),
                }
                self.store_vreg(*dst, Rax);
            }
            IrInst::CMemWrite { ptr, val, width } => {
                self.load_vreg(Rcx, *ptr);
                self.load_vreg(Rax, *val);
                match width {
                    CMemWidth::I64 | CMemWidth::F64 => self.code.extend([0x48, 0x89, 0x01]),
                    CMemWidth::U8 => self.code.extend([0x88, 0x01]),
                }
            }
            IrInst::CReadCStr { dst, ptr } => {
                self.load_vreg(Rcx, *ptr);
                self.call_label(Label::Helper(PeHelper::FromCstr));
                self.store_vreg(*dst, Rax);
            }
            IrInst::Nop => {}
        }
        Ok(())
    }

    // Write RBX backwards from RSI, leaving RSI at the first byte.
    fn integer_digits(&mut self) {
        self.mov_rr(Rax, Rbx);
        self.test_rr(Rax);
        let non_neg = self.local();
        self.jcc(0x89, non_neg); // jns
        self.code.extend([0x48, 0xf7, 0xd8]); // neg rax
        self.bind(non_neg);
        self.magnitude_digits();
    }

    // Write RAX backwards from RSI, prefixed by the sign of RBX.
    fn magnitude_digits(&mut self) {
        let dig_loop = self.local();
        self.bind(dig_loop);
        self.mov_imm64(Rdx, 0);
        self.mov_imm64(Rcx, 10);
        self.code.extend([0x48, 0xf7, 0xf1]); // div rcx
        self.code.extend([0x48, 0x83, 0xc2, 0x30]); // add rdx, '0'
        self.code.extend([0x48, 0xff, 0xce]); // dec rsi
        self.code.extend([0x88, 0x16]); // mov [rsi], dl
        self.test_rr(Rax);
        self.jcc(0x85, dig_loop);
        self.test_rr(Rbx);
        let done_sign = self.local();
        self.jcc(0x89, done_sign);
        self.code.extend([0x48, 0xff, 0xce]);
        self.code.extend([0xc6, 0x06, b'-']);
        self.bind(done_sign);
    }

    // Move the digits at RSI behind the string header at RDI and return it.
    fn finish_number(&mut self) {
        // len = (rdi + 39) - rsi
        self.mov_rr(Rcx, Rdi);
        self.code.extend([0x48, 0x83, 0xc1, 0x27]);
        self.sub_rr(Rcx, Rsi);
        self.store_mem(Rdi, 0, Rcx);
        // Copy bytes into rdi + 8
        self.mov_rr(Rax, Rdi);
        self.push(Rdi);
        self.code.extend([0x48, 0x83, 0xc7, 0x08]);
        self.code.extend([0xf3, 0xa4]); // rep movsb
        self.pop(Rax);
        self.pop(Rdi);
        self.pop(Rsi);
        self.pop(Rbx);
        self.code.push(0xc3);
    }

    // FloatToStr(rcx = f64 bits) -> rax. Six decimals with trailing zeros
    // removed, matching the other native backends.
    fn float_to_str(&mut self) {
        self.bind(Label::Helper(PeHelper::FloatToStr));
        let [special, zero, infinite, negative_infinite] = [(); 4].map(|()| self.local());
        self.mov_rr(Rax, Rcx);
        self.code.extend([0x48, 0x0f, 0xba, 0xf0, 63]); // btr rax, 63
        self.test_rr(Rax);
        self.jcc(0x84, zero);
        self.mov_imm64(Rdx, f64::INFINITY.to_bits() as i64);
        self.cmp_rr(Rax, Rdx);
        self.jcc(0x83, special); // jae
        self.push(Rbx);
        self.push(Rsi);
        self.push(Rdi);
        self.mov_rr(Rbx, Rcx);
        self.mov_imm64(Rcx, 40);
        self.call_label(Label::Helper(PeHelper::Alloc));
        self.mov_rr(Rdi, Rax);
        self.lea(Rsi, Rax, 39);
        self.mov_rr(Rax, Rbx);
        self.code.extend([0x48, 0x0f, 0xba, 0xf0, 63]);
        self.float_slot(0, true);
        self.mov_imm64(Rdx, 9e12f64.to_bits() as i64);
        self.cmp_rr(Rax, Rdx);
        let truncate = [0xf2, 0x48, 0x0f, 0x2c, 0xc0]; // cvttsd2si rax, xmm0
        let [scaled, whole] = [(); 2].map(|()| self.local());
        self.jcc(0x82, scaled); // jb
        self.code.extend(truncate);
        self.test_rr(Rax);
        self.mov_imm64(Rdx, i64::MAX);
        self.code.extend([0x48, 0x0f, 0x48, 0xc2]); // cmovs rax, rdx
        self.jmp(whole);

        self.bind(scaled);
        for (number, op) in [(1e6f64, 0x59), (0.5, 0x58)] {
            self.mov_imm64(Rdx, number.to_bits() as i64);
            self.code.extend([0x66, 0x48, 0x0f, 0x6e, 0xca]); // movq xmm1, rdx
            self.code.extend([0xf2, 0x0f, op, 0xc1]); // mulsd/addsd xmm0, xmm1
        }
        self.code.extend(truncate);
        self.mov_rr(R8, Rsi);
        self.mov_imm64(Rcx, 10);
        self.mov_imm64(R10, 6);
        let [digit, write, skip] = [(); 3].map(|()| self.local());
        self.bind(digit);
        self.code.extend([0x31, 0xd2, 0x48, 0xf7, 0xf1]); // xor edx, edx, div rcx
        self.test_rr(Rdx);
        self.jcc(0x85, write);
        self.cmp_rr(R8, Rsi);
        self.jcc(0x84, skip);
        self.bind(write);
        self.lea(Rsi, Rsi, -1);
        self.code.extend([0x80, 0xc2, b'0', 0x88, 0x16]); // add dl, '0', mov [rsi], dl
        self.bind(skip);
        self.code.extend([0x49, 0xff, 0xca]); // dec r10
        self.jcc(0x85, digit);
        self.cmp_rr(R8, Rsi);
        self.jcc(0x84, whole);
        self.lea(Rsi, Rsi, -1);
        self.code.extend([0xc6, 0x06, b'.']);
        self.bind(whole);
        self.magnitude_digits();
        self.finish_number();

        // Flags still compare the magnitude with infinity.
        self.bind(special);
        let not_a_number = self.local();
        self.jcc(0x85, not_a_number);
        self.test_rr(Rcx);
        self.jcc(0x88, negative_infinite); // js
        for (label, text) in [
            (infinite, "Inf"),
            (negative_infinite, "-Inf"),
            (not_a_number, "NaN"),
            (zero, "0"),
        ] {
            self.bind(label);
            let off = self.intern_str(text);
            self.mov_rodata(Rax, off);
            self.code.push(0xc3);
        }
    }

    // Percent(rcx = val, rdx = rate, r8 = subtract) -> rax. Floor
    // (100 * val + 50 +/- val * rate) / 100 over a signed 128-bit numerator.
    fn percent(&mut self) {
        self.bind(Label::Helper(PeHelper::Percent));
        self.mov_rr(R10, Rdx);
        self.mov_rr(R11, Rcx);
        self.mov_rr(Rax, Rcx);
        self.mov_imm64(Rcx, 100);
        self.code.extend([0x48, 0xf7, 0xe9]); // imul rcx
        self.code.extend([0x48, 0x83, 0xc0, 50]); // add rax, 50
        self.code.extend([0x48, 0x83, 0xd2, 0]); // adc rdx, 0
        self.mov_rr(R9, Rax);
        self.mov_rr(Rcx, Rdx);
        self.mov_rr(Rax, R11);
        self.code.extend([0x49, 0xf7, 0xea]); // imul r10
        self.test_rr(R8);
        let add = self.local();
        self.jcc(0x84, add);
        self.code
            .extend([0x48, 0xf7, 0xd8, 0x48, 0x83, 0xd2, 0, 0x48, 0xf7, 0xda]); // negate rdx:rax
        self.bind(add);
        self.add_rr(Rax, R9);
        self.code.extend([0x48, 0x11, 0xca]); // adc rdx, rcx
        // Reducing the high word into 0..99 makes the unsigned divide floor.
        self.mov_rr(R8, Rax);
        self.mov_rr(Rax, Rdx);
        self.mov_imm64(Rcx, 100);
        self.code.extend([0x48, 0x99, 0x48, 0xf7, 0xf9]); // cqo, idiv rcx
        self.lea(R9, Rdx, 100);
        self.test_rr(Rdx);
        self.code.extend([0x49, 0x0f, 0x48, 0xd1]); // cmovs rdx, r9
        self.mov_rr(Rax, R8);
        self.code.extend([0x48, 0xf7, 0xf1, 0xc3]); // div rcx, ret
    }

    fn stdout_handle(&mut self, h: &RuntimeNeeds) {
        if h.host_std {
            self.load_mem(Rcx, R15, 16);
        } else {
            self.mov_rr(Rcx, R15);
        }
    }

    fn emit_helpers(&mut self, h: &RuntimeNeeds) {
        if h.host_std {
            self.host_helpers();
        }
        for (i, used) in h.maps.into_iter().enumerate() {
            if used {
                self.bind(Label::Helper(PeHelper::Map(i == 1)));
                let (code, fixups) = super::x86_64::pe_map_code(i == 1);
                for at in fixups {
                    self.rel32_fixups
                        .push((self.code.len() + at, Label::Helper(PeHelper::Alloc)));
                }
                self.code.extend(code);
            }
        }
        if h.print_int {
            self.bind(Label::Helper(PeHelper::PrintInt));
            self.push(Rbx);
            self.push(Rsi);
            // Shadow space, fifth argument, bytes written, then a 24-byte buffer.
            self.sub_rsp(72);
            self.mov_rr(Rbx, Rcx);
            self.code.extend([0x48, 0x8d, 0x74, 0x24, 71]); // lea rsi,[rsp+71]
            self.code.extend([0xc6, 0x06, b'\n']);
            self.integer_digits();
            self.stdout_handle(h);
            self.mov_rr(Rdx, Rsi);
            self.code.extend([0x4c, 0x8d, 0x44, 0x24, 72]); // lea r8,[rsp+72]
            self.sub_rr(R8, Rsi);
            self.code.extend([0x4c, 0x8d, 0x4c, 0x24, 40]);
            self.mov_imm64(Rax, 0);
            self.store_mem(Rsp, 32, Rax);
            self.call_iat(WinImport::WriteFile);
            self.add_rsp(72);
            self.pop(Rsi);
            self.pop(Rbx);
            self.code.push(0xc3);
        }

        if h.alloc {
            // Alloc(rcx = bytes) -> rax
            self.bind(Label::Helper(PeHelper::Alloc));
            // Align rcx up to 8 bytes.
            self.code.extend([0x48, 0x83, 0xc1, 0x07]); // add rcx, 7
            self.code.extend([0x48, 0x83, 0xe1, 0xf8]); // and rcx, -8
            self.mov_rr(Rax, R12);
            self.mov_rr(Rdx, R12);
            self.add_rr(Rdx, Rcx);
            self.cmp_rr(Rdx, R13);
            let slow = self.local();
            self.jcc(0x87, slow); // ja slow
            self.mov_rr(R12, Rdx);
            self.code.push(0xc3);
            self.bind(slow);
            self.push(Rbx);
            self.mov_rr(Rbx, Rcx);
            self.sub_rsp(32);
            self.mov_imm64(Rcx, 0);
            self.mov_imm64(Rdx, 1 << 20);
            self.cmp_rr(Rbx, Rdx);
            self.code.extend([0x48, 0x0f, 0x47, 0xd3]); // cmova rdx, rbx
            self.push(Rdx);
            self.sub_rsp(40);
            self.mov_imm64(R8, 0x3000);
            self.mov_imm64(R9, 0x04);
            self.call_iat(WinImport::VirtualAlloc);
            self.add_rsp(40);
            self.pop(Rdx);
            self.mov_rr(R12, Rax);
            self.add_rr(R12, Rbx);
            self.mov_rr(R13, Rax);
            self.add_rr(R13, Rdx);
            self.add_rsp(32);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        if h.print_str {
            // PrintStr(rcx = clarity str ptr)
            self.bind(Label::Helper(PeHelper::PrintStr));
            self.push(Rbx);
            self.mov_rr(Rbx, Rcx);
            // 48 bytes: [rsp..rsp+32] shadow, [rsp+32] 5th arg lpOverlapped=0, [rsp+40] &written
            self.sub_rsp(48);
            self.stdout_handle(h); // hConsoleOutput
            self.mov_rr(Rdx, Rbx);
            self.code.extend([0x48, 0x83, 0xc2, 0x08]); // add rdx, 8 (bytes)
            self.load_mem(R8, Rbx, 0); // len
            self.code.extend([0x4c, 0x8d, 0x4c, 0x24, 0x28]); // lea r9, [rsp+40]
            self.mov_imm64(Rax, 0);
            self.store_mem(Rsp, 32, Rax);
            self.call_iat(WinImport::WriteFile);
            // Write trailing newline
            self.stdout_handle(h);
            self.mov_rodata(Rdx, self.nl_off);
            self.mov_imm64(R8, 1);
            self.code.extend([0x4c, 0x8d, 0x4c, 0x24, 0x28]);
            self.mov_imm64(Rax, 0);
            self.store_mem(Rsp, 32, Rax);
            self.call_iat(WinImport::WriteFile);
            self.add_rsp(48);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        if h.bool_to_str {
            // BoolToStr(rcx = 0/1) -> rax
            self.bind(Label::Helper(PeHelper::BoolToStr));
            self.test_rr(Rcx);
            let is_false = self.local();
            self.jcc(0x84, is_false);
            self.mov_rodata(Rax, self.yes_off);
            self.code.push(0xc3);
            self.bind(is_false);
            self.mov_rodata(Rax, self.no_off);
            self.code.push(0xc3);
        }
        if h.int_to_str {
            // IntToStr(rcx = i64) -> rax
            self.bind(Label::Helper(PeHelper::IntToStr));
            self.push(Rbx);
            self.push(Rsi);
            self.push(Rdi);
            self.mov_rr(Rbx, Rcx);
            self.mov_imm64(Rcx, 40);
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.mov_rr(Rdi, Rax); // string header
            self.mov_rr(Rsi, Rax);
            self.code.extend([0x48, 0x83, 0xc6, 0x27]); // cursor = buf + 39
            self.integer_digits();
            self.finish_number();
        }
        if h.float_string {
            self.float_to_str();
        }
        if h.concat {
            // Concat(rcx = a, rdx = b) -> rax
            self.bind(Label::Helper(PeHelper::Concat));
            self.push(Rbx);
            self.push(Rsi);
            self.push(Rdi);
            self.push(R14);
            self.mov_rr(Rbx, Rcx);
            self.mov_rr(R14, Rdx);
            self.load_mem(Rcx, Rbx, 0);
            self.load_mem(Rdx, R14, 0);
            self.add_rr(Rcx, Rdx);
            self.push(Rcx);
            self.code.extend([0x48, 0x83, 0xc1, 0x09]); // +8 len +1 nul
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.pop(Rcx);
            self.store_mem(Rax, 0, Rcx);
            self.push(Rax);
            self.mov_rr(Rdi, Rax);
            self.code.extend([0x48, 0x83, 0xc7, 0x08]);
            self.mov_rr(Rsi, Rbx);
            self.code.extend([0x48, 0x83, 0xc6, 0x08]);
            self.load_mem(Rcx, Rbx, 0);
            self.code.extend([0xf3, 0xa4]);
            self.mov_rr(Rsi, R14);
            self.code.extend([0x48, 0x83, 0xc6, 0x08]);
            self.load_mem(Rcx, R14, 0);
            self.code.extend([0xf3, 0xa4]);
            self.code.extend([0xc6, 0x07, 0x00]);
            self.pop(Rax);
            self.pop(R14);
            self.pop(Rdi);
            self.pop(Rsi);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        if h.str_eq {
            // StrEq(rcx = a, rdx = b) -> rax (0/1)
            self.bind(Label::Helper(PeHelper::StrEq));
            self.load_mem(Rax, Rcx, 0);
            self.load_mem(R8, Rdx, 0);
            self.cmp_rr(Rax, R8);
            let neq = self.local();
            self.jcc(0x85, neq);
            self.push(Rsi);
            self.push(Rdi);
            self.mov_rr(Rsi, Rcx);
            self.code.extend([0x48, 0x83, 0xc6, 0x08]);
            self.mov_rr(Rdi, Rdx);
            self.code.extend([0x48, 0x83, 0xc7, 0x08]);
            self.mov_rr(Rcx, Rax);
            self.code.extend([0xf3, 0xa6]); // repe cmpsb
            self.pop(Rdi);
            self.pop(Rsi);
            self.jcc(0x85, neq);
            self.mov_imm64(Rax, 1);
            self.code.push(0xc3);
            self.bind(neq);
            self.mov_imm64(Rax, 0);
            self.code.push(0xc3);
        }
        if h.str_contains {
            // StrContains(rcx = haystack, rdx = needle) -> rax (0/1)
            self.bind(Label::Helper(PeHelper::StrContains));
            self.load_mem(R8, Rcx, 0);
            self.load_mem(R9, Rdx, 0);
            let found = self.local();
            let not_found = self.local();
            let found_pop = self.local();
            let not_found_pop = self.local();
            let outer = self.local();
            self.test_rr(R9);
            self.jcc(0x84, found);
            self.cmp_rr(R9, R8);
            self.jcc(0x87, not_found);
            self.sub_rr(R8, R9);
            self.push(Rsi);
            self.push(Rdi);
            self.mov_rr(R10, Rcx);
            self.code.extend([0x49, 0x83, 0xc2, 0x08]); // add r10, 8
            self.mov_rr(R11, Rdx);
            self.code.extend([0x49, 0x83, 0xc3, 0x08]); // add r11, 8
            self.bind(outer);
            self.mov_rr(Rsi, R10);
            self.mov_rr(Rdi, R11);
            self.mov_rr(Rcx, R9);
            self.code.extend([0xf3, 0xa6]); // repe cmpsb
            self.jcc(0x84, found_pop);
            self.test_rr(R8);
            self.jcc(0x84, not_found_pop);
            self.code.extend([0x49, 0x83, 0xe8, 0x01]); // sub r8, 1
            self.code.extend([0x49, 0x83, 0xc2, 0x01]); // add r10, 1
            self.jmp(outer);
            self.bind(found_pop);
            self.pop(Rdi);
            self.pop(Rsi);
            self.bind(found);
            self.mov_imm64(Rax, 1);
            self.code.push(0xc3);
            self.bind(not_found_pop);
            self.pop(Rdi);
            self.pop(Rsi);
            self.bind(not_found);
            self.mov_imm64(Rax, 0);
            self.code.push(0xc3);
        }
        if h.percent {
            self.percent();
        }
        if h.list_new {
            // ListNew(rcx = len) -> rax ([len, cap, data_ptr])
            self.bind(Label::Helper(PeHelper::ListNew));
            self.push(Rbx);
            self.mov_rr(Rbx, Rcx);
            self.mov_imm64(Rcx, 24);
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.push(Rax);
            self.store_mem(Rax, 0, Rbx);
            self.mov_imm64(Rcx, 16);
            self.cmp_rr(Rbx, Rcx);
            self.code.extend([0x48, 0x0f, 0x4f, 0xcb]); // cmovg rcx, rbx
            self.store_mem(Rax, 8, Rcx);
            self.code.extend([0x48, 0xc1, 0xe1, 0x03]); // shl rcx, 3
            self.sub_rsp(8);
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.add_rsp(8);
            self.mov_rr(Rdx, Rax);
            self.pop(Rax);
            self.store_mem(Rax, 16, Rdx);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        if h.list_append {
            // ListAppend(rcx = list, rdx = val)
            self.bind(Label::Helper(PeHelper::ListAppend));
            self.push(Rbx);
            self.push(R14);
            self.mov_rr(Rbx, Rcx);
            self.mov_rr(R14, Rdx);
            self.load_mem(Rax, Rbx, 0); // len
            self.load_mem(R8, Rbx, 8); // cap
            self.cmp_rr(Rax, R8);
            let has_cap = self.local();
            self.jcc(0x8c, has_cap); // jl
            // Grow capacity: new_cap = cap * 2
            self.add_rr(R8, R8);
            self.store_mem(Rbx, 8, R8);
            self.mov_rr(Rcx, R8);
            self.code.extend([0x48, 0xc1, 0xe1, 0x03]);
            self.sub_rsp(8);
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.add_rsp(8);
            self.push(Rsi);
            self.push(Rdi);
            self.mov_rr(Rdi, Rax);
            self.load_mem(Rsi, Rbx, 16);
            self.load_mem(Rcx, Rbx, 0);
            self.code.extend([0x48, 0xc1, 0xe1, 0x03]);
            self.code.extend([0xf3, 0xa4]);
            self.pop(Rdi);
            self.pop(Rsi);
            self.store_mem(Rbx, 16, Rax);
            self.bind(has_cap);
            self.load_mem(Rax, Rbx, 0);
            self.load_mem(Rdx, Rbx, 16);
            self.mov_rr(Rcx, Rax);
            self.code.extend([0x48, 0xc1, 0xe1, 0x03]);
            self.add_rr(Rdx, Rcx);
            self.store_mem(Rdx, 0, R14);
            self.code.extend([0x48, 0xff, 0xc0]); // inc rax
            self.store_mem(Rbx, 0, Rax);
            self.pop(R14);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        if h.list_get {
            // ListGet(rcx = list, rdx = idx, r8 = default) -> rax
            self.bind(Label::Helper(PeHelper::ListGet));
            self.load_mem(Rax, Rcx, 0);
            self.cmp_rr(Rdx, Rax);
            let oob = self.local();
            self.jcc(0x83, oob); // jae
            self.load_mem(Rax, Rcx, 16);
            self.mov_rr(Rcx, Rdx);
            self.code.extend([0x48, 0xc1, 0xe1, 0x03]);
            self.add_rr(Rax, Rcx);
            self.load_mem(Rax, Rax, 0);
            self.code.push(0xc3);
            self.bind(oob);
            self.mov_rr(Rax, R8);
            self.code.push(0xc3);
        }
        if h.list_take {
            // ListTake(rcx = list, rdx = count) -> rax
            self.bind(Label::Helper(PeHelper::ListTake));
            self.push(Rbx);
            self.push(R14);
            self.mov_rr(Rbx, Rcx);
            self.load_mem(Rax, Rbx, 0);
            self.cmp_rr(Rdx, Rax);
            self.code.extend([0x48, 0x0f, 0x4c, 0xc2]); // cmovl rax, rdx
            self.mov_imm64(Rcx, 0);
            self.cmp_rr(Rax, Rcx);
            self.code.extend([0x48, 0x0f, 0x4c, 0xc1]); // cmovl rax, rcx
            self.mov_rr(R14, Rax);
            self.mov_rr(Rcx, R14);
            self.sub_rsp(8);
            self.call_label(Label::Helper(PeHelper::ListNew));
            self.add_rsp(8);
            self.push(Rsi);
            self.push(Rdi);
            self.load_mem(Rdi, Rax, 16);
            self.load_mem(Rsi, Rbx, 16);
            self.mov_rr(Rcx, R14);
            self.code.extend([0x48, 0xc1, 0xe1, 0x03]);
            self.code.extend([0xf3, 0xa4]);
            self.pop(Rdi);
            self.pop(Rsi);
            self.pop(R14);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        if h.clock {
            // ClockMs() -> rax via GetTickCount64
            self.bind(Label::Helper(PeHelper::ClockMs));
            self.sub_rsp(40);
            self.call_iat(WinImport::GetTickCount64);
            self.add_rsp(40);
            self.code.push(0xc3);
        }
        if h.file_read || h.file_write {
            // WidePath(rcx = path str) -> rax (NUL-terminated UTF-16)
            self.bind(Label::Helper(PeHelper::WidePath));
            self.push(Rbx);
            self.push(R14);
            self.sub_rsp(56);
            self.mov_rr(Rbx, Rcx);
            self.load_mem(Rcx, Rbx, 0);
            self.code.extend([0x48, 0x8d, 0x4c, 0x09, 0x02]); // lea rcx, [rcx + rcx + 2]
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.mov_rr(R14, Rax);
            self.mov_imm64(Rcx, 65001); // CP_UTF8
            self.mov_imm64(Rdx, 0);
            self.lea(R8, Rbx, 8);
            self.load_mem(R9, Rbx, 0);
            self.store_mem(Rsp, 32, R14);
            self.store_mem(Rsp, 40, R9);
            self.call_iat(WinImport::MultiByteToWideChar);
            self.code.extend([0x89, 0xc0]); // zero extend int
            self.code.extend([0x66, 0x41, 0xc7, 0x04, 0x46, 0, 0]); // mov word [r14 + rax * 2], 0
            self.mov_rr(Rax, R14);
            self.add_rsp(56);
            self.pop(R14);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        if h.file_write {
            // FileWrite(rcx = path str, rdx = content str) via CreateFileW + WriteFile + CloseHandle
            self.bind(Label::Helper(PeHelper::FileWrite));
            self.push(Rbx);
            self.push(R14);
            self.mov_rr(R14, Rdx);
            self.sub_rsp(72);
            // CreateFileW(path, GENERIC_WRITE=0x40000000, 0, NULL, CREATE_ALWAYS=2, FILE_ATTRIBUTE_NORMAL=0x80, NULL)
            self.call_label(Label::Helper(PeHelper::WidePath));
            self.mov_rr(Rcx, Rax);
            self.mov_imm64(Rdx, 0x4000_0000);
            self.mov_imm64(R8, 0);
            self.mov_imm64(R9, 0);
            self.mov_imm64(Rax, 2);
            self.store_mem(Rsp, 32, Rax);
            self.mov_imm64(Rax, 0x80);
            self.store_mem(Rsp, 40, Rax);
            self.mov_imm64(Rax, 0);
            self.store_mem(Rsp, 48, Rax);
            self.call_iat(WinImport::CreateFileW);
            self.mov_rr(Rbx, Rax);
            self.mov_imm64(Rcx, -1);
            self.cmp_rr(Rbx, Rcx);
            let fw_done = self.local();
            self.jcc(0x84, fw_done);
            self.mov_rr(Rcx, Rbx);
            self.mov_rr(Rdx, R14);
            self.code.extend([0x48, 0x83, 0xc2, 0x08]);
            self.load_mem(R8, R14, 0);
            self.code.extend([0x4c, 0x8d, 0x4c, 0x24, 0x38]); // lea r9, [rsp+56]
            self.mov_imm64(Rax, 0);
            self.store_mem(Rsp, 32, Rax);
            self.call_iat(WinImport::WriteFile);
            self.mov_rr(Rcx, Rbx);
            self.call_iat(WinImport::CloseHandle);
            self.bind(fw_done);
            self.add_rsp(72);
            self.pop(R14);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        if h.file_read {
            // FileRead(rcx = path str) -> rax (clarity str), empty when the open fails.
            // RBX = string, RSI = bytes read, R14 = capacity, RDI = handle.
            self.bind(Label::Helper(PeHelper::FileRead));
            let saved = [Rbx, R14, Rsi, Rdi];
            for r in saved {
                self.push(r);
            }
            self.sub_rsp(72);
            self.call_label(Label::Helper(PeHelper::WidePath));
            self.mov_rr(Rcx, Rax);
            // CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL)
            self.mov_imm64(Rdx, 0x8000_0000);
            self.mov_imm64(R8, 1);
            self.mov_imm64(R9, 0);
            for (off, value) in [(32, 3), (40, 0x80), (48, 0)] {
                self.mov_imm64(Rax, value);
                self.store_mem(Rsp, off, Rax);
            }
            self.call_iat(WinImport::CreateFileW);
            self.mov_rr(Rdi, Rax);
            self.mov_imm64(Rsi, 0);
            self.mov_imm64(R14, 65536);
            self.lea(Rcx, R14, 8);
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.mov_rr(Rbx, Rax);
            let [read, close, done] = [(); 3].map(|()| self.local());
            self.mov_imm64(Rcx, -1);
            self.cmp_rr(Rdi, Rcx);
            self.jcc(0x84, done);
            self.bind(read);
            self.mov_rr(Rcx, Rdi);
            self.lea(Rdx, Rbx, 8);
            self.add_rr(Rdx, Rsi);
            self.mov_rr(R8, R14);
            self.sub_rr(R8, Rsi);
            self.lea(R9, Rsp, 56);
            self.mov_imm64(Rax, 0);
            self.store_mem(Rsp, 32, Rax);
            self.store_mem(Rsp, 56, Rax);
            self.call_iat(WinImport::ReadFile);
            self.load_mem(Rax, Rsp, 56);
            self.test_rr(Rax); // zero at the end of the file and on failure
            self.jcc(0x84, close);
            self.add_rr(Rsi, Rax);
            self.cmp_rr(Rsi, R14);
            self.jcc(0x82, read); // jb
            self.add_rr(R14, R14);
            self.lea(Rcx, R14, 8);
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.push(Rsi);
            self.push(Rdi);
            self.lea(Rdi, Rax, 8);
            self.mov_rr(Rcx, Rsi);
            self.lea(Rsi, Rbx, 8);
            self.code.extend([0xf3, 0xa4]); // rep movsb
            self.pop(Rdi);
            self.pop(Rsi);
            self.mov_rr(Rbx, Rax);
            self.jmp(read);
            self.bind(close);
            self.mov_rr(Rcx, Rdi);
            self.call_iat(WinImport::CloseHandle);
            self.bind(done);
            self.store_mem(Rbx, 0, Rsi);
            self.mov_rr(Rax, Rbx);
            self.add_rsp(72);
            for r in saved.into_iter().rev() {
                self.pop(r);
            }
            self.code.push(0xc3);
        }
        if h.serve_http {
            self.serve_http();
        }
        if h.c_ffi_str {
            // StrToCstr(rcx = clarity str) -> rax (NUL-terminated C string)
            self.bind(Label::Helper(PeHelper::StrToCstr));
            self.push(Rbx);
            self.push(R14);
            self.push(Rsi);
            self.push(Rdi);
            self.mov_rr(Rbx, Rcx);
            self.load_mem(R14, Rbx, 0);
            self.mov_rr(Rcx, R14);
            self.code.extend([0x48, 0x83, 0xc1, 0x01]); // add rcx, 1
            self.sub_rsp(8);
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.add_rsp(8);
            self.mov_rr(Rdi, Rax);
            self.mov_rr(Rsi, Rbx);
            self.code.extend([0x48, 0x83, 0xc6, 0x08]); // add rsi, 8
            self.mov_rr(Rcx, R14);
            self.code.extend([0xf3, 0xa4, 0xc6, 0x07, 0x00]); // rep movsb; mov byte [rdi], 0
            self.pop(Rdi);
            self.pop(Rsi);
            self.pop(R14);
            self.pop(Rbx);
            self.code.push(0xc3);

            // FromCstr(rcx = const char*) -> rax (clarity str)
            self.bind(Label::Helper(PeHelper::FromCstr));
            self.push(Rbx);
            self.push(R14);
            self.push(Rsi);
            self.push(Rdi);
            self.mov_rr(Rbx, Rcx);
            let null_case = self.local();
            let done = self.local();
            self.test_rr(Rbx);
            self.jcc(0x84, null_case);
            self.mov_rr(Rdi, Rbx);
            self.mov_imm64(Rcx, -1);
            self.code.extend([0x31, 0xc0, 0xf2, 0xae, 0x48, 0xf7, 0xd1]);
            self.code.extend([0x48, 0x8d, 0x71, 0xff]); // lea rsi, [rcx - 1] (len)
            self.mov_rr(R14, Rsi);
            self.mov_rr(Rcx, R14);
            self.code.extend([0x48, 0x83, 0xc1, 0x08]); // add rcx, 8
            self.sub_rsp(8);
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.add_rsp(8);
            self.store_mem(Rax, 0, R14);
            self.mov_rr(Rdi, Rax);
            self.code.extend([0x48, 0x83, 0xc7, 0x08]);
            self.mov_rr(Rsi, Rbx);
            self.mov_rr(Rcx, R14);
            self.code.extend([0xf3, 0xa4]);
            self.jmp(done);
            self.bind(null_case);
            self.mov_imm64(Rcx, 8);
            self.sub_rsp(8);
            self.call_label(Label::Helper(PeHelper::Alloc));
            self.add_rsp(8);
            self.mov_imm64(Rcx, 0);
            self.store_mem(Rax, 0, Rcx);
            self.bind(done);
            self.pop(Rdi);
            self.pop(Rsi);
            self.pop(R14);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        if h.trap {
            self.bind(Label::Helper(PeHelper::Trap));
            self.fail_with("clarity runtime trap");
        }
    }

    fn fail_with(&mut self, message: &str) {
        let off = self.intern_str(message);
        self.mov_rodata(Rax, off);
        self.fail();
    }

    // Print the string at RAX to stderr and exit with status 1. Callers jump
    // here from any stack depth, so realign RSP for the Win32 calls.
    fn fail(&mut self) {
        self.code.extend([0x48, 0x83, 0xe4, 0xf0]); // and rsp, -16
        self.sub_rsp(48);
        self.load_mem(Rbx, Rax, 0);
        self.lea(Rsi, Rax, 8);
        self.code.extend([0xc6, 0x44, 0x24, 40, b'\n']); // mov byte [rsp + 40], '\n'
        self.mov_imm64(Rcx, -12);
        self.call_iat(WinImport::GetStdHandle);
        self.mov_rr(Rdi, Rax);
        for newline in [false, true] {
            self.mov_rr(Rcx, Rdi);
            if newline {
                self.lea(Rdx, Rsp, 40);
                self.mov_imm64(R8, 1);
            } else {
                self.mov_rr(Rdx, Rsi);
                self.mov_rr(R8, Rbx);
            }
            self.lea(R9, Rsp, 44);
            self.mov_imm64(Rax, 0);
            self.store_mem(Rsp, 32, Rax);
            self.call_iat(WinImport::WriteFile);
        }
        self.mov_imm64(Rcx, 1);
        self.call_iat(WinImport::ExitProcess);
        self.code.push(0xcc);
    }

    fn lea(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst, base);
        self.code.push(0x8d);
        self.modrm_disp(dst as u8, base, disp);
    }

    fn host_checked(&mut self, api: WinImport) {
        self.call_iat(api);
        self.code.extend([0x85, 0xc0]); // test eax,eax (BOOL)
        self.jcc(0x84, Label::Helper(PeHelper::HostTrap));
    }

    fn host_ensure(&mut self) {
        self.bind(Label::Helper(PeHelper::HostEnsure));
        self.load_mem(Rax, R15, 0);
        self.test_rr(Rax);
        let ready = self.local();
        self.jcc(0x85, ready);
        // Stack arguments 0..80, SECURITY_ATTRIBUTES 80..104, STARTUPINFOA
        // 104..208, PROCESS_INFORMATION 208..232. Child handles at 184,192.
        self.push(Rbx);
        self.sub_rsp(240);
        self.mov_imm64(Rax, 0);
        for off in (32..240).step_by(8) {
            self.store_mem(Rsp, off, Rax);
        }
        for (off, value) in [(80, 24), (96, 1), (104, 104), (164, 0x100)] {
            self.mov_imm64(Rax, value);
            self.store_mem(Rsp, off, Rax);
        }
        self.mov_imm64(Rcx, -12);
        self.call_iat(WinImport::GetStdHandle);
        self.store_mem(Rsp, 200, Rax);
        for (read_base, read_off, write_base, write_off, parent) in
            [(Rsp, 184, R15, 0, 0), (R15, 8, Rsp, 192, 8)]
        {
            self.lea(Rcx, read_base, read_off);
            self.lea(Rdx, write_base, write_off);
            self.lea(R8, Rsp, 80);
            self.mov_imm64(R9, 0);
            self.host_checked(WinImport::CreatePipe);
            self.load_mem(Rcx, R15, parent);
            self.mov_imm64(Rdx, 1);
            self.mov_imm64(R8, 0);
            self.host_checked(WinImport::SetHandleInformation);
        }
        self.mov_imm64(Rcx, 32768 + WSADATA_SIZE + SHELL.len() as i64);
        self.call_label(Label::Helper(PeHelper::Alloc));
        self.mov_rr(Rbx, Rax);
        // The Wine fallback runs the whole buffer. The first launch skips SHELL.
        for (i, &byte) in SHELL.iter().chain(b"\"").enumerate() {
            self.code.extend([0xc6, 0x43, i as u8, byte]);
        }
        self.lea(Rbx, Rbx, SHELL.len() as i32);
        let suffix = self.local();
        for name in ["CLARITY_RT_BIN", "CLARITY_BIN"] {
            let env = self.intern_str(name);
            self.mov_rodata(Rcx, env + 8);
            self.lea(Rdx, Rbx, 1);
            self.mov_imm64(R8, 32750);
            self.call_iat(WinImport::GetEnvironmentVariableA);
            self.code.extend([0x89, 0xc0]); // zero extend DWORD
            self.mov_imm64(Rdx, 32750);
            self.cmp_rr(Rax, Rdx);
            self.jcc(0x83, Label::Helper(PeHelper::HostTrap));
            self.test_rr(Rax);
            self.jcc(0x85, suffix);
        }
        for (i, &byte) in b"clarity.exe".iter().enumerate() {
            self.code.extend([0xc6, 0x43, i as u8 + 1, byte]);
        }
        self.mov_imm64(Rax, 11);
        self.bind(suffix);
        self.add_rr(Rax, Rbx);
        for (i, &byte) in b"\" __native-rt\0".iter().enumerate() {
            self.code.extend([0xc6, 0x40, i as u8 + 1, byte]);
        }
        self.host_spawn();
        for off in [184, 192, 208, 216] {
            self.load_mem(Rcx, Rsp, off);
            self.call_iat(WinImport::CloseHandle);
        }
        // Windows always returns a process handle. Wine returns none for a
        // Unix program, which cannot inherit its fd-less anonymous pipes.
        self.load_mem(Rax, Rsp, 208);
        self.test_rr(Rax);
        let spawned = self.local();
        self.jcc(0x85, spawned);
        self.host_socket();
        self.lea(Rbx, Rbx, -(SHELL.len() as i32));
        self.host_spawn();
        self.load_mem(Rcx, Rsp, 184);
        self.winsock("closesocket");
        let start = self.rodata.len();
        self.rodata.extend(SHELL_SCRIPT);
        self.mov_rodata(Rcx, start);
        self.mov_imm64(Rdx, SHELL_SCRIPT.len() as i64);
        self.call_label(Label::Helper(PeHelper::HostRaw(false)));
        self.bind(spawned);
        self.add_rsp(240);
        self.pop(Rbx);
        self.bind(ready);
        self.code.push(0xc3);
    }

    // CreateProcessA(NULL, rbx, NULL, NULL, TRUE, 0, NULL, NULL, &startup, &process)
    // in the HostEnsure frame.
    fn host_spawn(&mut self) {
        for (arg, value) in [(32, 1), (40, 0), (48, 0), (56, 0)] {
            self.mov_imm64(Rax, value);
            self.store_mem(Rsp, arg, Rax);
        }
        for (arg, off) in [(64, 104), (72, 208)] {
            self.lea(Rax, Rsp, off);
            self.store_mem(Rsp, arg, Rax);
        }
        self.mov_imm64(Rcx, 0);
        self.mov_rr(Rdx, Rbx);
        self.mov_imm64(R8, 0);
        self.mov_imm64(R9, 0);
        self.host_checked(WinImport::CreateProcessA);
    }

    fn winsock(&mut self, symbol: &str) {
        let import = self.intern_ext_import("WS2_32.dll", symbol);
        self.call_ext_iat(import);
    }

    // Winsock calls that return a nonzero int on failure.
    fn winsock_checked(&mut self, symbol: &str) {
        self.winsock_or(symbol, Label::Helper(PeHelper::HostTrap));
    }

    fn winsock_or(&mut self, symbol: &str, failed: Label) {
        self.winsock(symbol);
        self.code.extend([0x85, 0xc0]); // test eax, eax
        self.jcc(0x85, failed);
    }

    // Replace both pipes with one connected loopback socket. Wine sockets own
    // Unix fds. The HostEnsure frame lends sockaddr slots at 80 and 208, a
    // length at 96 and the child's standard handles at 184 and 192.
    fn host_socket(&mut self) {
        const CLIENT: i32 = 0;
        const LISTENER: i32 = 8;
        for slot in [CLIENT, LISTENER] {
            self.load_mem(Rcx, R15, slot);
            self.call_iat(WinImport::CloseHandle);
        }
        self.mov_imm64(Rcx, 0x202);
        self.lea(Rdx, Rbx, 32768);
        self.winsock_checked("WSAStartup");
        for slot in [CLIENT, LISTENER] {
            // WSASocketA without WSA_FLAG_OVERLAPPED allows synchronous ReadFile.
            self.mov_imm64(Rcx, 2); // AF_INET
            self.mov_imm64(Rdx, 1); // SOCK_STREAM
            self.mov_imm64(R8, 0);
            self.mov_imm64(R9, 0);
            self.store_mem(Rsp, 32, R9);
            self.store_mem(Rsp, 40, R9);
            self.winsock("WSASocketA");
            self.store_mem(R15, slot, Rax);
            self.reject_invalid_socket();
        }
        // sockaddr_in { AF_INET, port 0, 127.0.0.1 }
        for (off, value) in [(80, 0x0100_007f_0000_0002), (88, 0), (96, 16)] {
            self.mov_imm64(Rax, value);
            self.store_mem(Rsp, off, Rax);
        }
        self.load_mem(Rcx, R15, LISTENER);
        self.lea(Rdx, Rsp, 80);
        self.mov_imm64(R8, 16);
        self.winsock_checked("bind");
        self.load_mem(Rcx, R15, LISTENER);
        self.mov_imm64(Rdx, 1);
        self.winsock_checked("listen");
        self.socket_name(LISTENER);
        self.load_mem(Rcx, R15, CLIENT);
        self.lea(Rdx, Rsp, 80);
        self.mov_imm64(R8, 16);
        self.winsock_checked("connect");
        self.load_mem(Rcx, R15, LISTENER);
        self.lea(Rdx, Rsp, 208);
        self.lea(R8, Rsp, 96);
        self.winsock("accept");
        for child in [184, 192] {
            self.store_mem(Rsp, child, Rax);
        }
        self.reject_invalid_socket();
        // Another local process may have connected first.
        self.socket_name(CLIENT);
        self.load_mem(Rax, Rsp, 80);
        self.load_mem(Rcx, Rsp, 208);
        self.cmp_rr(Rax, Rcx);
        self.jcc(0x85, Label::Helper(PeHelper::HostTrap));
        self.load_mem(Rcx, R15, LISTENER);
        self.winsock("closesocket");
        self.load_mem(Rcx, R15, CLIENT);
        self.store_mem(R15, 8, Rcx);
        // Requests are several small writes. Disable Nagle's delay.
        self.mov_imm64(Rdx, 6); // IPPROTO_TCP
        self.mov_imm64(R8, 1); // TCP_NODELAY
        self.lea(R9, Rsp, 96);
        self.store_mem(R9, 0, R8);
        self.mov_imm64(Rax, 4);
        self.store_mem(Rsp, 32, Rax);
        self.winsock_checked("setsockopt");
    }

    // ServeHttp(rcx = port, rdx = body) -> rax. Answers one request on 127.0.0.1 and
    // returns the bytes sent, or -1 when any Winsock call fails.
    fn serve_http(&mut self) {
        const RESULT: i32 = 48;
        const ADDRESS: i32 = 56;
        const OPTION: i32 = 72;
        const BUFFER: i32 = 80; // WSADATA, then the request
        const BUFFER_SIZE: i64 = 1024;
        const FRAME: u32 = 80 + 1024 + 8; // 8 realigns RSP after four pushes and the return address
        const _: () = assert!(WSADATA_SIZE <= BUFFER_SIZE);

        // RBX = listener, RDI = client, R14 = body then response, RSI = bytes sent.
        self.bind(Label::Helper(PeHelper::ServeHttp));
        let saved = [Rbx, Rsi, Rdi, R14];
        for r in saved {
            self.push(r);
        }
        self.sub_rsp(FRAME);
        let [finish, close_listener, close_client, received, send, sent] =
            [(); 6].map(|()| self.local());
        self.mov_rr(R14, Rdx);
        self.mov_imm64(Rax, -1);
        self.store_mem(Rsp, RESULT, Rax);

        // sockaddr_in { AF_INET, htons(port), 127.0.0.1 }
        self.code.extend([0x86, 0xcd, 0x0f, 0xb7, 0xc9]); // xchg ch, cl; movzx ecx, cx
        self.code.extend([0x48, 0xc1, 0xe1, 16]); // shl rcx, 16
        self.mov_imm64(Rax, 0x0100_007f_0000_0002);
        self.add_rr(Rax, Rcx);
        self.store_mem(Rsp, ADDRESS, Rax);
        self.mov_imm64(Rax, 0);
        self.store_mem(Rsp, ADDRESS + 8, Rax);

        self.mov_imm64(Rcx, 0x202);
        self.lea(Rdx, Rsp, BUFFER);
        self.winsock_or("WSAStartup", finish);
        self.mov_imm64(Rcx, 2); // AF_INET
        self.mov_imm64(Rdx, 1); // SOCK_STREAM
        self.mov_imm64(R8, 0);
        self.mov_imm64(R9, 0);
        self.store_mem(Rsp, 32, R9);
        self.store_mem(Rsp, 40, R9);
        self.winsock("WSASocketA");
        self.mov_rr(Rbx, Rax);
        self.jump_if_invalid_socket(finish);

        self.mov_rr(Rcx, Rbx);
        self.mov_imm64(Rdx, 0xffff); // SOL_SOCKET
        self.mov_imm64(R8, 4); // SO_REUSEADDR
        self.store_mem(Rsp, 32, R8);
        self.lea(R9, Rsp, OPTION);
        self.mov_imm64(Rax, 1);
        self.store_mem(R9, 0, Rax);
        self.winsock_or("setsockopt", close_listener);
        self.mov_rr(Rcx, Rbx);
        self.lea(Rdx, Rsp, ADDRESS);
        self.mov_imm64(R8, 16);
        self.winsock_or("bind", close_listener);
        self.mov_rr(Rcx, Rbx);
        self.mov_imm64(Rdx, 1);
        self.winsock_or("listen", close_listener);
        self.mov_rr(Rcx, Rbx);
        self.mov_imm64(Rdx, 0);
        self.mov_imm64(R8, 0);
        self.winsock("accept");
        self.mov_rr(Rdi, Rax);
        self.jump_if_invalid_socket(close_listener);

        self.mov_rr(Rcx, Rdi);
        self.lea(Rdx, Rsp, BUFFER);
        self.mov_imm64(R8, BUFFER_SIZE);
        self.mov_imm64(R9, 0);
        self.winsock("recv");
        self.code.extend([0x48, 0x63, 0xc0]); // movsxd rax, eax
        self.test_rr(Rax);
        self.jcc(0x8f, received); // jg
        // The peer sent no request: 0 on an orderly close, -1 on an error.
        self.store_mem(Rsp, RESULT, Rax);
        self.jmp(close_client);

        self.bind(received);
        let prefix = self.intern_str("HTTP/1.1 200 OK\r\nContent-Length: ");
        let suffix = self.intern_str("\r\nConnection: close\r\n\r\n");
        self.load_mem(Rcx, R14, 0);
        self.call_label(Label::Helper(PeHelper::IntToStr));
        self.mov_rodata(Rcx, prefix);
        self.mov_rr(Rdx, Rax);
        self.call_label(Label::Helper(PeHelper::Concat));
        self.mov_rr(Rcx, Rax);
        self.mov_rodata(Rdx, suffix);
        self.call_label(Label::Helper(PeHelper::Concat));
        self.mov_rr(Rcx, Rax);
        self.mov_rr(Rdx, R14);
        self.call_label(Label::Helper(PeHelper::Concat));
        self.mov_rr(R14, Rax);
        self.mov_imm64(Rsi, 0);

        self.bind(send);
        self.load_mem(R8, R14, 0);
        self.sub_rr(R8, Rsi);
        self.jcc(0x84, sent); // jz
        // `send` takes an int length.
        self.mov_imm64(Rax, 1 << 30);
        self.cmp_rr(R8, Rax);
        self.code.extend([0x4c, 0x0f, 0x47, 0xc0]); // cmova r8, rax
        self.mov_rr(Rcx, Rdi);
        self.lea(Rdx, R14, 8);
        self.add_rr(Rdx, Rsi);
        self.mov_imm64(R9, 0);
        self.winsock("send");
        self.code.extend([0x48, 0x63, 0xc0]); // movsxd rax, eax
        self.test_rr(Rax);
        self.jcc(0x8e, close_client); // jle
        self.add_rr(Rsi, Rax);
        self.jmp(send);
        self.bind(sent);
        self.store_mem(Rsp, RESULT, Rsi);

        self.bind(close_client);
        self.mov_rr(Rcx, Rdi);
        self.winsock("closesocket");
        self.bind(close_listener);
        self.mov_rr(Rcx, Rbx);
        self.winsock("closesocket");
        self.bind(finish);
        self.load_mem(Rax, Rsp, RESULT);
        self.add_rsp(FRAME);
        for r in saved.into_iter().rev() {
            self.pop(r);
        }
        self.code.push(0xc3);
    }

    fn reject_invalid_socket(&mut self) {
        self.jump_if_invalid_socket(Label::Helper(PeHelper::HostTrap));
    }

    fn jump_if_invalid_socket(&mut self, target: Label) {
        self.mov_imm64(Rcx, -1);
        self.cmp_rr(Rax, Rcx);
        self.jcc(0x84, target);
    }

    fn socket_name(&mut self, slot: i32) {
        self.load_mem(Rcx, R15, slot);
        self.lea(Rdx, Rsp, 80);
        self.lea(R8, Rsp, 96);
        self.winsock_checked("getsockname");
    }

    fn host_scalar(&mut self, read: bool, width: i64) {
        self.mov_imm64(Rdx, width);
        self.call_label(Label::Helper(PeHelper::HostScalar(read)));
    }

    fn host_value(&mut self, read: bool, kind: HostValKind) {
        if !self.host_values.contains(&(read, kind)) {
            self.host_values.push((read, kind));
        }
        self.call_label(Label::Helper(PeHelper::HostValue(read, kind)));
    }

    fn host_helpers(&mut self) {
        use PeHelper::*;
        self.bind(Label::Helper(HostTrap));
        self.fail_with("clarity: native stdlib runtime unavailable (set CLARITY_RT_BIN)");
        self.bind(Label::Helper(HostError));
        self.host_value(true, HostValKind::Str);
        self.fail();
        self.host_ensure();
        for read in [false, true] {
            // Scalar uses a zeroed eight-byte slot for short reads.
            self.bind(Label::Helper(HostScalar(read)));
            self.sub_rsp(40);
            if read {
                self.mov_imm64(Rcx, 0);
            }
            self.store_mem(Rsp, 32, Rcx);
            self.lea(Rcx, Rsp, 32);
            self.call_label(Label::Helper(HostRaw(read)));
            self.load_mem(Rax, Rsp, 32);
            self.add_rsp(40);
            self.code.push(0xc3);

            // RCX points to the buffer, RDX holds the remaining byte count.
            self.bind(Label::Helper(HostRaw(read)));
            self.push(Rbx);
            self.push(Rsi);
            self.sub_rsp(56);
            self.mov_rr(Rbx, Rcx);
            self.mov_rr(Rsi, Rdx);
            let again = self.local();
            let done = self.local();
            self.bind(again);
            self.test_rr(Rsi);
            self.jcc(0x84, done);
            self.mov_imm64(Rax, 0);
            self.store_mem(Rsp, 32, Rax);
            self.store_mem(Rsp, 40, Rax);
            self.load_mem(Rcx, R15, if read { 8 } else { 0 });
            self.mov_rr(Rdx, Rbx);
            self.mov_rr(R8, Rsi);
            self.lea(R9, Rsp, 40);
            self.host_checked(if read {
                WinImport::ReadFile
            } else {
                WinImport::WriteFile
            });
            self.load_mem(Rax, Rsp, 40);
            self.test_rr(Rax);
            self.jcc(0x84, Label::Helper(HostTrap));
            self.add_rr(Rbx, Rax);
            self.sub_rr(Rsi, Rax);
            self.jmp(again);
            self.bind(done);
            self.add_rsp(56);
            self.pop(Rsi);
            self.pop(Rbx);
            self.code.push(0xc3);
        }
        // Generating a container can enqueue its element codec.
        let mut i = 0;
        while let Some(&(read, kind)) = self.host_values.get(i) {
            self.bind(Label::Helper(HostValue(read, kind)));
            self.host_codec(read, kind.into());
            i += 1;
        }
    }

    fn host_codec(&mut self, read: bool, shape: WireShape) {
        use WireShape::*;
        self.push(Rbx);
        self.push(Rsi);
        self.push(Rdi);
        self.sub_rsp(32);
        if matches!(shape, Text | List(_) | Tagged(..)) {
            if !read {
                self.mov_rr(Rbx, Rcx);
                self.load_mem(Rcx, Rbx, 0);
            }
            self.host_scalar(read, if matches!(shape, Tagged(..)) { 1 } else { 4 });
            self.mov_rr(Rsi, Rax);
        }
        match shape {
            Empty => self.mov_imm64(Rax, 0),
            Scalar => self.host_scalar(read, 8),
            Text => {
                if read {
                    self.lea(Rcx, Rsi, 8);
                    self.call_label(Label::Helper(PeHelper::Alloc));
                    self.mov_rr(Rbx, Rax);
                    self.store_mem(Rbx, 0, Rsi);
                }
                self.lea(Rcx, Rbx, 8);
                self.mov_rr(Rdx, Rsi);
                self.call_label(Label::Helper(PeHelper::HostRaw(read)));
                self.mov_rr(Rax, Rbx);
            }
            List(inner) => {
                if read {
                    self.mov_rr(Rcx, Rsi);
                    self.call_label(Label::Helper(PeHelper::ListNew));
                    self.mov_rr(Rbx, Rax);
                }
                self.load_mem(Rdi, Rbx, 16);
                let again = self.local();
                let done = self.local();
                self.bind(again);
                self.test_rr(Rsi);
                self.jcc(0x84, done);
                if !read {
                    self.load_mem(Rcx, Rdi, 0);
                }
                self.host_value(read, inner);
                if read {
                    self.store_mem(Rdi, 0, Rax);
                }
                self.lea(Rdi, Rdi, 8);
                self.lea(Rsi, Rsi, -1);
                self.jmp(again);
                self.bind(done);
                self.mov_rr(Rax, Rbx);
            }
            Tagged(ok, err) => {
                if read {
                    self.mov_imm64(Rcx, 16);
                    self.call_label(Label::Helper(PeHelper::Alloc));
                    self.mov_rr(Rbx, Rax);
                    self.store_mem(Rbx, 0, Rsi);
                }
                let other = self.local();
                let done = self.local();
                self.test_rr(Rsi);
                self.jcc(0x85, other);
                if !read {
                    self.load_mem(Rcx, Rbx, 8);
                }
                self.host_value(read, ok);
                self.jmp(done);
                self.bind(other);
                if !read && err != HostValKind::Void {
                    self.load_mem(Rcx, Rbx, 8);
                }
                self.host_value(read, err);
                self.bind(done);
                if read {
                    self.store_mem(Rbx, 8, Rax);
                }
                self.mov_rr(Rax, Rbx);
            }
        }
        self.add_rsp(32);
        self.pop(Rdi);
        self.pop(Rsi);
        self.pop(Rbx);
        self.code.push(0xc3);
    }

    fn resolve_fixups(&mut self) -> Result<(), String> {
        for (off, label) in &self.rel32_fixups {
            let target = *self
                .labels
                .get(label)
                .ok_or_else(|| "PE64: unresolved internal label".to_string())?;
            let disp = (target as isize) - ((*off + 4) as isize);
            let disp32 =
                i32::try_from(disp).map_err(|_| "PE64: branch out of range".to_string())?;
            self.code[*off..*off + 4].copy_from_slice(&disp32.to_le_bytes());
        }
        Ok(())
    }
}

fn align_up(value: u32, align: u32) -> u32 {
    value.next_multiple_of(align)
}

struct RdataLayout {
    bytes: Vec<u8>,
    import_dir_rva: u32,
    import_dir_size: u32,
    iat_rva: u32,
    iat_size: u32,
    iat_entry_rvas: [u32; KERNEL32_IMPORTS.len()],
    ext_iat_entry_rvas: Vec<u32>,
    rodata_start_rva: u32,
}

fn build_rdata(
    rdata_rva: u32,
    user_rodata: &[u8],
    fixups: &[IatFixup],
    ext_imports: &[ExtImport],
) -> RdataLayout {
    let mut buf = Vec::new();
    let imports: Vec<_> = KERNEL32_IMPORTS
        .iter()
        .enumerate()
        .filter(|(id, _)| fixups.iter().any(|f| f.import as usize == *id))
        .collect();
    let n = imports.len();

    // Fast path when no extra C FFI DLLs exist: keep exact byte-identical layout (1,536-byte PE).
    if ext_imports.is_empty() {
        let iat_off = 0usize;
        let iat_size = ((n + 1) * 8) as u32;
        buf.resize(iat_off + iat_size as usize, 0);

        let idt_off = buf.len();
        let idt_size = 40u32;
        buf.resize(idt_off + idt_size as usize, 0);

        let ilt_off = buf.len();
        buf.resize(ilt_off + (n + 1) * 8, 0);

        let dll_name_off = buf.len();
        buf.extend(b"KERNEL32.dll\0");
        buf.resize(buf.len().next_multiple_of(2), 0);

        let mut hint_rvas = [0u64; KERNEL32_IMPORTS.len()];
        for (i, (_, name)) in imports.iter().enumerate() {
            let entry_off = buf.len();
            hint_rvas[i] = (rdata_rva + entry_off as u32) as u64;
            buf.extend(0u16.to_le_bytes());
            buf.extend(name.as_bytes());
            buf.push(0);
            buf.resize(buf.len().next_multiple_of(2), 0);
        }

        let mut iat_entry_rvas = [0u32; KERNEL32_IMPORTS.len()];
        for i in 0..n {
            let rva_bytes = hint_rvas[i].to_le_bytes();
            buf[ilt_off + i * 8..ilt_off + (i + 1) * 8].copy_from_slice(&rva_bytes);
            buf[iat_off + i * 8..iat_off + (i + 1) * 8].copy_from_slice(&rva_bytes);
            iat_entry_rvas[imports[i].0] = rdata_rva + (iat_off + i * 8) as u32;
        }

        let ilt_rva = rdata_rva + ilt_off as u32;
        let dll_rva = rdata_rva + dll_name_off as u32;
        let iat_rva = rdata_rva + iat_off as u32;
        buf[idt_off..idt_off + 4].copy_from_slice(&ilt_rva.to_le_bytes());
        buf[idt_off + 12..idt_off + 16].copy_from_slice(&dll_rva.to_le_bytes());
        buf[idt_off + 16..idt_off + 20].copy_from_slice(&iat_rva.to_le_bytes());

        buf.resize(buf.len().next_multiple_of(16), 0);
        let rodata_start_rva = rdata_rva + buf.len() as u32;
        buf.extend(user_rodata);

        return RdataLayout {
            bytes: buf,
            import_dir_rva: rdata_rva + idt_off as u32,
            import_dir_size: idt_size,
            iat_rva,
            iat_size,
            iat_entry_rvas,
            ext_iat_entry_rvas: Vec::new(),
            rodata_start_rva,
        };
    }

    // Group external C FFI DLLs alongside KERNEL32.dll.
    let mut dll_groups: Vec<(String, Vec<(Option<usize>, Option<usize>, String)>)> = Vec::new();
    dll_groups.push((
        "KERNEL32.dll".to_string(),
        imports
            .iter()
            .map(|(id, name)| (Some(*id), None, (*name).to_string()))
            .collect(),
    ));
    for (ext_idx, ext) in ext_imports.iter().enumerate() {
        if let Some((_, list)) = dll_groups
            .iter_mut()
            .find(|(d, _)| d.eq_ignore_ascii_case(&ext.dll))
        {
            list.push((None, Some(ext_idx), ext.symbol.clone()));
        } else {
            dll_groups.push((
                ext.dll.clone(),
                vec![(None, Some(ext_idx), ext.symbol.clone())],
            ));
        }
    }

    // Contiguous IAT slots for all DLLs at offset 0.
    let iat_off = 0usize;
    let mut dll_iat_offs = Vec::with_capacity(dll_groups.len());
    for (_, syms) in &dll_groups {
        dll_iat_offs.push(buf.len());
        buf.resize(buf.len() + (syms.len() + 1) * 8, 0);
    }
    let iat_size = buf.len() as u32;

    // Import Directory Table: (dll_groups.len() + 1) * 20 bytes.
    let idt_off = buf.len();
    let idt_size = ((dll_groups.len() + 1) * 20) as u32;
    buf.resize(idt_off + idt_size as usize, 0);

    // ILT slots for all DLLs.
    let mut dll_ilt_offs = Vec::with_capacity(dll_groups.len());
    for (_, syms) in &dll_groups {
        dll_ilt_offs.push(buf.len());
        buf.resize(buf.len() + (syms.len() + 1) * 8, 0);
    }

    // DLL name strings.
    let mut dll_name_offs = Vec::with_capacity(dll_groups.len());
    for (dll, _) in &dll_groups {
        dll_name_offs.push(buf.len());
        buf.extend(dll.as_bytes());
        buf.push(0);
        buf.resize(buf.len().next_multiple_of(2), 0);
    }

    // Hint/Name entries + populate ILT, IAT, and IDT descriptors.
    let mut iat_entry_rvas = [0u32; KERNEL32_IMPORTS.len()];
    let mut ext_iat_entry_rvas = vec![0u32; ext_imports.len()];
    for (g_idx, (_, syms)) in dll_groups.iter().enumerate() {
        let ilt_base = dll_ilt_offs[g_idx];
        let iat_base = dll_iat_offs[g_idx];
        for (i, (k_id, e_id, sym)) in syms.iter().enumerate() {
            let entry_off = buf.len();
            let hint_rva = (rdata_rva + entry_off as u32) as u64;
            buf.extend(0u16.to_le_bytes());
            buf.extend(sym.as_bytes());
            buf.push(0);
            buf.resize(buf.len().next_multiple_of(2), 0);

            let rva_bytes = hint_rva.to_le_bytes();
            buf[ilt_base + i * 8..ilt_base + (i + 1) * 8].copy_from_slice(&rva_bytes);
            buf[iat_base + i * 8..iat_base + (i + 1) * 8].copy_from_slice(&rva_bytes);
            let slot_rva = rdata_rva + (iat_base + i * 8) as u32;
            if let Some(kid) = k_id {
                iat_entry_rvas[*kid] = slot_rva;
            }
            if let Some(eid) = e_id {
                ext_iat_entry_rvas[*eid] = slot_rva;
            }
        }
        let desc = idt_off + g_idx * 20;
        let ilt_rva = rdata_rva + ilt_base as u32;
        let dll_rva = rdata_rva + dll_name_offs[g_idx] as u32;
        let iat_rva = rdata_rva + iat_base as u32;
        buf[desc..desc + 4].copy_from_slice(&ilt_rva.to_le_bytes());
        buf[desc + 12..desc + 16].copy_from_slice(&dll_rva.to_le_bytes());
        buf[desc + 16..desc + 20].copy_from_slice(&iat_rva.to_le_bytes());
    }

    buf.resize(buf.len().next_multiple_of(16), 0);
    let rodata_start_rva = rdata_rva + buf.len() as u32;
    buf.extend(user_rodata);

    RdataLayout {
        bytes: buf,
        import_dir_rva: rdata_rva + idt_off as u32,
        import_dir_size: idt_size,
        iat_rva: rdata_rva + iat_off as u32,
        iat_size,
        iat_entry_rvas,
        ext_iat_entry_rvas,
        rodata_start_rva,
    }
}

pub fn emit_pe64(program: &IrProgram, proof_cert: Option<&[u8]>) -> Result<Vec<u8>, String> {
    let lowered = super::x86_64::scalar_kernels(program);
    let program = &*lowered;
    let mut h = RuntimeNeeds::used_by(program, NativeTarget::Pe64)?;
    h.alloc |= h.file_write; // UTF-16 path conversion
    let mut emitter = PeEmitter::new(program, &h);
    emitter.emit_program(program, &h)?;

    let text_vsize = emitter.code.len().max(1) as u32;
    let text_rsize = align_up(text_vsize, FILE_ALIGN);
    let rdata_rva = TEXT_RVA + align_up(text_vsize, SECTION_ALIGN);
    let rdata = build_rdata(
        rdata_rva,
        &emitter.rodata,
        &emitter.iat_fixups,
        &emitter.ext_imports,
    );
    let rdata_vsize = rdata.bytes.len().max(1) as u32;
    let rdata_rsize = align_up(rdata_vsize, FILE_ALIGN);

    // Patch RIP-relative IAT calls and rodata LEAs.
    for fix in &emitter.iat_fixups {
        let next_rip_rva = TEXT_RVA + (fix.code_offset + 4) as u32;
        let target_rva = rdata.iat_entry_rvas[fix.import as usize];
        let disp = (target_rva as i64 - next_rip_rva as i64) as i32;
        emitter.code[fix.code_offset..fix.code_offset + 4].copy_from_slice(&disp.to_le_bytes());
    }
    for fix in &emitter.ext_iat_fixups {
        let next_rip_rva = TEXT_RVA + (fix.code_offset + 4) as u32;
        let target_rva = rdata.ext_iat_entry_rvas[fix.ext_idx];
        let disp = (target_rva as i64 - next_rip_rva as i64) as i32;
        emitter.code[fix.code_offset..fix.code_offset + 4].copy_from_slice(&disp.to_le_bytes());
    }
    for fix in &emitter.rodata_fixups {
        let next_rip_rva = TEXT_RVA + (fix.code_offset + 4) as u32;
        let target_rva = rdata.rodata_start_rva + fix.rodata_offset as u32;
        let disp = (target_rva as i64 - next_rip_rva as i64) as i32;
        emitter.code[fix.code_offset..fix.code_offset + 4].copy_from_slice(&disp.to_le_bytes());
    }

    let mut cproof_payload = Vec::new();
    if let Some(cert) = proof_cert {
        let len = u32::try_from(cert.len()).map_err(|_| "proof certificate exceeds 4 GiB")?;
        cproof_payload.extend(len.to_le_bytes());
        cproof_payload.extend(cert);
    }

    let has_proof = proof_cert.is_some();
    let num_sections = 2u16 + u16::from(has_proof) + u16::from(h.c_callbacks);
    let size_of_headers = align_up(
        DOS_HEADER_SIZE as u32 + 24 + 240 + 40 * u32::from(num_sections),
        FILE_ALIGN,
    );
    let text_raw_off = size_of_headers;
    let rdata_raw_off = text_raw_off + text_rsize;

    let cproof_rva = rdata_rva + align_up(rdata_vsize, SECTION_ALIGN);
    let cproof_vsize = cproof_payload.len().max(1) as u32;
    let cproof_rsize = if has_proof {
        align_up(cproof_vsize, FILE_ALIGN)
    } else {
        0
    };
    let cproof_raw_off = rdata_raw_off + rdata_rsize;

    let state_rva = if has_proof {
        cproof_rva + align_up(cproof_vsize, SECTION_ALIGN)
    } else {
        cproof_rva
    };

    let state_size = if h.c_callbacks { 24u32 } else { 0 };
    let size_of_image = state_rva + align_up(state_size, SECTION_ALIGN);
    for &off in &emitter.state_refs {
        let disp = state_rva as i32 - (TEXT_RVA as i32 + off as i32 + 4);
        emitter.code[off..off + 4].copy_from_slice(&disp.to_le_bytes());
    }

    let mut out = Vec::with_capacity((cproof_raw_off + cproof_rsize) as usize);

    // 1. DOS Header (0x00..0x80)
    out.extend(b"MZ");
    out.resize(0x3c, 0);
    out.extend((DOS_HEADER_SIZE as u32).to_le_bytes()); // e_lfanew = 0x80
    // Minimal DOS stub message
    let stub = b"\x0e\x1f\xba\x0e\x00\xb4\x09\xcd\x21\xb8\x01\x4c\xcd\x21This program requires Windows x64.\r\n$";
    out.extend(stub);
    out.resize(DOS_HEADER_SIZE, 0);

    // 2. PE Signature + COFF File Header (24 bytes)
    out.extend(b"PE\0\0");
    out.extend(0x8664u16.to_le_bytes()); // Machine: AMD64
    out.extend(num_sections.to_le_bytes());
    out.extend(0u32.to_le_bytes()); // TimeDateStamp
    out.extend(0u32.to_le_bytes()); // PointerToSymbolTable
    out.extend(0u32.to_le_bytes()); // NumberOfSymbols
    out.extend(240u16.to_le_bytes()); // SizeOfOptionalHeader (PE32+ standard)
    out.extend(0x0022u16.to_le_bytes()); // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE

    // 3. PE32+ Optional Header (240 bytes)
    let opt_start = out.len();
    out.extend(0x020bu16.to_le_bytes()); // Magic: PE32+
    out.push(14); // MajorLinkerVersion
    out.push(0); // MinorLinkerVersion
    out.extend(text_rsize.to_le_bytes()); // SizeOfCode
    out.extend((rdata_rsize + cproof_rsize).to_le_bytes()); // SizeOfInitializedData
    out.extend(state_size.to_le_bytes()); // SizeOfUninitializedData
    out.extend(TEXT_RVA.to_le_bytes()); // AddressOfEntryPoint
    out.extend(TEXT_RVA.to_le_bytes()); // BaseOfCode
    out.extend(IMAGE_BASE.to_le_bytes()); // ImageBase
    out.extend(SECTION_ALIGN.to_le_bytes()); // SectionAlignment
    out.extend(FILE_ALIGN.to_le_bytes()); // FileAlignment
    out.extend(6u16.to_le_bytes()); // MajorOperatingSystemVersion
    out.extend(0u16.to_le_bytes()); // MinorOperatingSystemVersion
    out.extend(0u16.to_le_bytes()); // MajorImageVersion
    out.extend(0u16.to_le_bytes()); // MinorImageVersion
    out.extend(6u16.to_le_bytes()); // MajorSubsystemVersion
    out.extend(0u16.to_le_bytes()); // MinorSubsystemVersion
    out.extend(0u32.to_le_bytes()); // Win32VersionValue
    out.extend(size_of_image.to_le_bytes()); // SizeOfImage
    out.extend(size_of_headers.to_le_bytes()); // SizeOfHeaders
    out.extend(0u32.to_le_bytes()); // CheckSum
    out.extend(3u16.to_le_bytes()); // Subsystem: IMAGE_SUBSYSTEM_WINDOWS_CUI
    out.extend(0x8160u16.to_le_bytes()); // DllCharacteristics (HIGH_ENTROPY_VA|DYNAMIC_BASE|NX_COMPAT|TERMINAL_SERVER_AWARE)
    out.extend(STACK_SIZE.to_le_bytes()); // SizeOfStackReserve
    out.extend(STACK_SIZE.to_le_bytes()); // SizeOfStackCommit
    out.extend((1u64 << 20).to_le_bytes()); // SizeOfHeapReserve
    out.extend(0x1000u64.to_le_bytes()); // SizeOfHeapCommit
    out.extend(0u32.to_le_bytes()); // LoaderFlags
    out.extend(16u32.to_le_bytes()); // NumberOfRvaAndSizes

    // 16 Data Directories (128 bytes)
    let mut dirs = [(0u32, 0u32); 16];
    dirs[1] = (rdata.import_dir_rva, rdata.import_dir_size); // Import Table
    dirs[12] = (rdata.iat_rva, rdata.iat_size); // IAT
    for (rva, size) in dirs {
        out.extend(rva.to_le_bytes());
        out.extend(size.to_le_bytes());
    }
    debug_assert_eq!(out.len() - opt_start, 240);

    // 4. Section Headers (40 bytes each)
    let push_section = |out: &mut Vec<u8>,
                        name: &[u8; 8],
                        vsize: u32,
                        rva: u32,
                        rsize: u32,
                        raw_off: u32,
                        chars: u32| {
        out.extend(name);
        out.extend(vsize.to_le_bytes());
        out.extend(rva.to_le_bytes());
        out.extend(rsize.to_le_bytes());
        out.extend(raw_off.to_le_bytes());
        out.extend(0u32.to_le_bytes()); // PointerToRelocations
        out.extend(0u32.to_le_bytes()); // PointerToLinenumbers
        out.extend(0u16.to_le_bytes()); // NumberOfRelocations
        out.extend(0u16.to_le_bytes()); // NumberOfLinenumbers
        out.extend(chars.to_le_bytes());
    };

    push_section(
        &mut out,
        b".text\0\0\0",
        text_vsize,
        TEXT_RVA,
        text_rsize,
        text_raw_off,
        0x6000_0020, // CNT_CODE | MEM_EXECUTE | MEM_READ
    );
    push_section(
        &mut out,
        b".rdata\0\0",
        rdata_vsize,
        rdata_rva,
        rdata_rsize,
        rdata_raw_off,
        0x4000_0040, // CNT_INITIALIZED_DATA | MEM_READ
    );
    if has_proof {
        push_section(
            &mut out,
            CLARITY_PE_PROOF_SECTION,
            cproof_vsize,
            cproof_rva,
            cproof_rsize,
            cproof_raw_off,
            0x4000_0040, // CNT_INITIALIZED_DATA | MEM_READ
        );
    }

    if h.c_callbacks {
        push_section(
            &mut out,
            b".data\0\0\0",
            state_size,
            state_rva,
            0,
            0,
            0xc000_0080,
        );
    }

    // 5. Section raw data
    out.resize(text_raw_off as usize, 0);
    out.extend(&emitter.code);
    out.resize(rdata_raw_off as usize, 0);
    out.extend(&rdata.bytes);
    if has_proof {
        out.resize(cproof_raw_off as usize, 0);
        out.extend(&cproof_payload);
        out.resize((cproof_raw_off + cproof_rsize) as usize, 0);
    } else {
        out.resize((rdata_raw_off + rdata_rsize) as usize, 0);
    }

    Ok(out)
}

fn read_bytes<const N: usize>(buf: &[u8], at: usize) -> Option<[u8; N]> {
    buf.get(at..)?.get(..N)?.try_into().ok()
}

pub fn read_pe_proof_certificate(pe_bytes: &[u8]) -> Option<Vec<u8>> {
    if pe_bytes.get(..2) != Some(b"MZ") {
        return None;
    }
    let lfanew = u32::from_le_bytes(read_bytes(pe_bytes, 0x3c)?) as usize;
    if pe_bytes.get(lfanew..lfanew.checked_add(4)?) != Some(b"PE\0\0") {
        return None;
    }
    let coff = lfanew.checked_add(4)?;
    let machine = u16::from_le_bytes(read_bytes(pe_bytes, coff)?);
    if machine != 0x8664 {
        return None;
    }
    let num_sections = u16::from_le_bytes(read_bytes(pe_bytes, coff + 2)?) as usize;
    let opt_size = u16::from_le_bytes(read_bytes(pe_bytes, coff + 16)?) as usize;
    let opt_off = coff.checked_add(20)?;
    if u16::from_le_bytes(read_bytes(pe_bytes, opt_off)?) != 0x020b {
        return None;
    }
    let sec_table = opt_off.checked_add(opt_size)?;
    for i in 0..num_sections {
        let sh = sec_table.checked_add(i.checked_mul(40)?)?;
        let name = read_bytes::<8>(pe_bytes, sh)?;
        if &name != CLARITY_PE_PROOF_SECTION {
            continue;
        }
        let raw_size = u32::from_le_bytes(read_bytes(pe_bytes, sh + 16)?) as usize;
        let raw_ptr = u32::from_le_bytes(read_bytes(pe_bytes, sh + 20)?) as usize;
        let section = pe_bytes.get(raw_ptr..)?.get(..raw_size)?;
        let cert_len = u32::from_le_bytes(read_bytes(section, 0)?) as usize;
        return Some(section.get(4..)?.get(..cert_len)?.to_vec());
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::x86_64::tests::example;
    use std::collections::BTreeMap;
    use std::process::Command;

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn modular_pe_instructions() {
        use crate::backend::x86_64::{
            CompiledX86_64,
            tests::{execute, modular_cases},
        };
        let (ir, expected) = modular_cases();
        let h = RuntimeNeeds::used_by(&ir, NativeTarget::Pe64).unwrap();
        let f = ir.func(ir.entry.unwrap());
        let mut e = PeEmitter::new(&ir, &h);
        // Exercise the actual PE frame loads, arithmetic and result stores on Linux.
        // Replace only the surrounding entry point and OS output calls.
        e.code.extend([0x48, 0x89, 0xe5, 0x48, 0x81, 0xec]);
        let frame = (f.vreg_types.len() * 8).next_multiple_of(16);
        e.code.extend((frame as u32).to_le_bytes());
        for inst in &f.blocks[0].insts {
            if matches!(inst, IrInst::ConstInt { .. } | IrInst::ModLinearSum { .. }) {
                e.emit_inst(f, inst).unwrap();
            }
            if let IrInst::ModLinearSum { dst, .. } = inst {
                e.mov_imm64(Rax, 1);
                e.mov_imm64(Rdi, 1);
                e.code.extend([0x48, 0x8d, 0xb5]);
                e.code.extend(e.vreg_off(*dst).to_le_bytes());
                e.mov_imm64(Rdx, 8);
                e.code.extend([0x0f, 0x05]);
            }
        }
        e.mov_imm64(Rax, 60);
        e.mov_imm64(Rdi, 0);
        e.code.extend([0x0f, 0x05]);
        let bin = CompiledX86_64 {
            code: e.code,
            rodata: vec![],
            entry_offset: 0,
            func_offsets: BTreeMap::new(),
            code_fixups: vec![],
            rodata_fixups: vec![],
            c_imports: vec![],
            got_fixups: vec![],
            has_c_callbacks: false,
            cb_state_fixups: vec![],
            stats: Default::default(),
        };
        let out = execute(&crate::backend::elf::emit_elf64(&bin, None));
        assert!(out.status.success());
        let want: Vec<_> = expected
            .lines()
            .flat_map(|line| line.parse::<i64>().unwrap().to_le_bytes())
            .collect();
        assert_eq!(out.stdout, want);
        assert!(emit_pe64(&ir, None).unwrap().starts_with(b"MZ"));
    }
    fn read_cstr(buf: &[u8], off: usize) -> Option<String> {
        let slice = buf.get(off..)?;
        let end = slice.iter().position(|&b| b == 0)?;
        std::str::from_utf8(&slice[..end]).ok().map(String::from)
    }

    #[test]
    fn compact_imports_and_bitcasts() {
        use crate::backend::x86_64::tests::{numeric_cases, print_42, source};
        for (p, names) in [
            (source("function main() {}"), vec!["ExitProcess"]),
            (
                source("function main() returns Integer { return 42 }"),
                vec!["ExitProcess"],
            ),
            (
                print_42(false),
                vec!["GetStdHandle", "WriteFile", "ExitProcess"],
            ),
        ] {
            let pe = emit_pe64(&p, None).unwrap();
            assert_eq!(pe.len(), 1536);
            assert!(!pe.windows(10).any(|w| w == b"WS2_32.dll"));
            let word = |i: usize| u32::from_le_bytes(pe[i..i + 4].try_into().unwrap()) as usize;
            let opt = word(60) + 24;
            let section = opt + 240 + 40;
            let raw = |rva: usize| word(section + 20) + (rva - word(section + 12));
            let directory = raw(word(opt + 120));
            let ilt = raw(word(directory));
            let iat = raw(word(directory + 16));
            let bytes = 8 * (names.len() + 1);
            assert_eq!(word(opt + 212), bytes);
            assert_eq!(&pe[iat..iat + bytes], &pe[ilt..ilt + bytes]);
            assert_eq!(&pe[iat + bytes - 8..iat + bytes], &[0; 8]);
            for (i, name) in names.iter().enumerate() {
                assert_eq!(
                    read_cstr(&pe, raw(word(iat + 8 * i)) + 2).as_deref(),
                    Some(*name)
                );
            }
        }
        let server = source(r#"function main() { let sent = serveHttpOnce(8000, "body") }"#);
        let pe = emit_pe64(&server, None).unwrap();
        for name in ["WS2_32.dll", "WSAStartup", "bind", "accept", "send"] {
            let name = [name.as_bytes(), b"\0"].concat();
            assert!(pe.windows(name.len()).any(|w| w == name));
        }
        let (mut ir, _) = numeric_cases();
        let image = emit_pe64(&ir, None).unwrap();
        let mut casts = 0;
        for inst in ir
            .functions
            .iter_mut()
            .flat_map(|f| &mut f.blocks)
            .flat_map(|b| &mut b.insts)
        {
            if let IrInst::BitcastFloatToInt { dst, src } | IrInst::BitcastIntToFloat { dst, src } =
                *inst
            {
                *inst = IrInst::Copy { dst, src };
                casts += 1;
            }
        }
        assert!(casts >= 10);
        assert_eq!(image, emit_pe64(&ir, None).unwrap());
    }

    #[test]
    fn pe64_proof_certificate_round_trip_and_truncation_safety() {
        let ir = example();
        let payload = b"clarity-blake3-proof-cert-payload-v1";
        let pe = emit_pe64(&ir, Some(payload)).expect("emit PE64");
        assert_eq!(read_pe_proof_certificate(&pe), Some(payload.to_vec()));

        let plain = emit_pe64(&ir, None).expect("emit plain PE64");
        assert_eq!(read_pe_proof_certificate(&plain), None);

        // Truncation safety: never panic on any prefix.
        for n in 0..pe.len().min(1024) {
            let _ = read_pe_proof_certificate(&pe[..n]);
        }
        // Truncating inside the proof section returns None.
        assert_eq!(read_pe_proof_certificate(&pe[..pe.len() - 512]), None);
    }

    #[test]
    fn pe64_headers_sections_and_kernel32_import_table_are_valid() {
        let ir = example();
        let pe = emit_pe64(&ir, Some(b"cert")).expect("emit PE64");

        assert_eq!(&pe[0..2], b"MZ");
        let lfanew = u32::from_le_bytes(pe[0x3c..0x40].try_into().unwrap()) as usize;
        assert_eq!(lfanew, 0x80);
        assert_eq!(&pe[lfanew..lfanew + 4], b"PE\0\0");

        let coff = lfanew + 4;
        assert_eq!(
            u16::from_le_bytes(pe[coff..coff + 2].try_into().unwrap()),
            0x8664
        );
        let num_sections = u16::from_le_bytes(pe[coff + 2..coff + 4].try_into().unwrap());
        assert_eq!(num_sections, 3);
        let opt = coff + 20;
        assert_eq!(
            u16::from_le_bytes(pe[opt..opt + 2].try_into().unwrap()),
            0x020b
        );
        let entry_rva = u32::from_le_bytes(pe[opt + 16..opt + 20].try_into().unwrap());
        assert_eq!(entry_rva, TEXT_RVA);
        let subsystem = u16::from_le_bytes(pe[opt + 68..opt + 70].try_into().unwrap());
        assert_eq!(subsystem, 3);

        // Parse section table
        let sec_table = opt + 240;
        let mut sections = BTreeMap::new();
        for i in 0..num_sections as usize {
            let sh = sec_table + i * 40;
            let name = std::str::from_utf8(&pe[sh..sh + 8])
                .unwrap()
                .trim_end_matches('\0')
                .to_string();
            let rva = u32::from_le_bytes(pe[sh + 12..sh + 16].try_into().unwrap());
            let rsize = u32::from_le_bytes(pe[sh + 16..sh + 20].try_into().unwrap());
            let rptr = u32::from_le_bytes(pe[sh + 20..sh + 24].try_into().unwrap());
            assert_eq!(rva % SECTION_ALIGN, 0);
            assert_eq!(rsize % FILE_ALIGN, 0);
            assert_eq!(rptr % FILE_ALIGN, 0);
            sections.insert(name, (rva, rsize, rptr));
        }
        assert!(sections.contains_key(".text"));
        assert!(sections.contains_key(".rdata"));
        assert!(sections.contains_key(".cproof"));

        // Walk Import Directory Table inside .rdata
        let import_rva = u32::from_le_bytes(pe[opt + 120..opt + 124].try_into().unwrap());
        let (rdata_rva, _, rdata_raw) = sections[".rdata"];
        let rva_to_raw = |rva: u32| -> usize { (rdata_raw + (rva - rdata_rva)) as usize };
        let idt_raw = rva_to_raw(import_rva);
        let ilt_rva = u32::from_le_bytes(pe[idt_raw..idt_raw + 4].try_into().unwrap());
        let dll_rva = u32::from_le_bytes(pe[idt_raw + 12..idt_raw + 16].try_into().unwrap());
        assert_eq!(
            read_cstr(&pe, rva_to_raw(dll_rva)).as_deref(),
            Some("KERNEL32.dll")
        );

        let mut imported = Vec::new();
        let mut cur = rva_to_raw(ilt_rva);
        loop {
            let entry = u64::from_le_bytes(pe[cur..cur + 8].try_into().unwrap());
            if entry == 0 {
                break;
            }
            let name_off = rva_to_raw(entry as u32) + 2; // skip 2-byte hint
            imported.push(read_cstr(&pe, name_off).unwrap());
            cur += 8;
        }
        assert_eq!(
            imported,
            ["GetStdHandle", "WriteFile", "VirtualAlloc", "ExitProcess"]
        );

        // Verify `/usr/bin/file` identifies it as a genuine Windows x86-64 PE32+ console binary.
        if let Ok(path) = std::env::temp_dir().canonicalize() {
            let exe = path.join(format!("clarity_pe_test_{}.exe", std::process::id()));
            std::fs::write(&exe, &pe).unwrap();
            let out = Command::new("file").arg(&exe).output();
            let _ = std::fs::remove_file(&exe);
            if let Ok(out) = out
                && out.status.success()
            {
                let desc = String::from_utf8_lossy(&out.stdout);
                assert!(
                    desc.contains("PE32+ executable") && desc.contains("x86-64"),
                    "unexpected `file` output: {desc}"
                );
            }
        }
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn execute_pe_code(mut e: PeEmitter) -> std::process::Output {
        use crate::backend::x86_64::{CompiledX86_64, tests::execute};
        e.resolve_fixups().unwrap();
        let data = e.code.len().next_multiple_of(8);
        for fix in e.rodata_fixups {
            let at = fix.code_offset;
            let rel = (data + fix.rodata_offset - at - 4) as i32;
            e.code[at..at + 4].copy_from_slice(&rel.to_le_bytes());
        }
        let bin = CompiledX86_64 {
            code: e.code,
            rodata: e.rodata,
            entry_offset: 0,
            func_offsets: BTreeMap::new(),
            code_fixups: vec![],
            rodata_fixups: vec![],
            c_imports: vec![],
            got_fixups: vec![],
            has_c_callbacks: false,
            cb_state_fixups: vec![],
            stats: Default::default(),
        };
        execute(&crate::backend::elf::emit_elf64(&bin, None))
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn pe_kernel_instructions() {
        use crate::backend::x86_64::tests::{bulk_cases, map_cases};
        for (ir, want) in [
            bulk_cases(),
            (map_cases(), "39\n0\n-1\n40\n1\n1\n88\n40\n".repeat(2)),
        ] {
            let ir = super::super::x86_64::scalar_kernels(&ir);
            let mut h = RuntimeNeeds::used_by(&ir, NativeTarget::Pe64).unwrap();
            let mut e = PeEmitter::new(&ir, &h);
            // Run the PE functions and helpers with a stack-backed arena
            // and Linux writes of the raw result words.
            e.sub_rsp(1 << 20);
            e.mov_rr(R12, Rsp);
            e.mov_rr(R13, Rsp);
            e.mov_imm64(Rax, 1 << 20);
            e.add_rr(R13, Rax);
            e.call_label(Label::Func(ir.entry.unwrap()));
            e.mov_imm64(Rax, 60);
            e.mov_imm64(Rdi, 0);
            e.code.extend([0x0f, 0x05]);
            e.bind(Label::Helper(PeHelper::PrintInt));
            e.push(Rcx);
            e.mov_rr(Rsi, Rsp);
            e.mov_imm64(Rax, 1);
            e.mov_imm64(Rdi, 1);
            e.mov_imm64(Rdx, 8);
            e.code.extend([0x0f, 0x05]);
            e.pop(Rcx);
            e.code.push(0xc3);
            h.print_int = false;
            e.emit_function(ir.func(ir.entry.unwrap())).unwrap();
            e.emit_helpers(&h);
            let out = execute_pe_code(e);
            assert!(out.status.success());
            let words: Vec<_> = out
                .stdout
                .chunks_exact(8)
                .map(|w| i64::from_le_bytes(w.try_into().unwrap()))
                .collect();
            assert_eq!(
                words,
                want.lines()
                    .map(|line| line.parse::<i64>().unwrap())
                    .collect::<Vec<_>>()
            );
        }
    }
    #[test]
    fn bulk_kernels_compile() {
        let (ir, _) = crate::backend::x86_64::tests::bulk_cases();
        emit_pe64(&ir, None).unwrap();
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn pe_host_partial_transfers() {
        use crate::backend::x86_64::tests::source;
        let ir = source(
            r#"from "clarity:data" use { blake3 }
function main() {
    let digest = blake3(blake3("hello"))
}"#,
        );
        let h = RuntimeNeeds::used_by(&ir, NativeTarget::Pe64).unwrap();
        let mut e = PeEmitter::new(&ir, &h);
        // Pre-opened pipes point into the stack arena. Both responses are "ok".
        e.sub_rsp(65536);
        e.lea(R15, Rsp, 32);
        e.lea(R12, R15, 512);
        e.lea(R13, R15, 64000);
        for (slot, offset) in [(0, 64), (8, 16)] {
            e.lea(Rax, R15, offset);
            e.store_mem(R15, slot, Rax);
        }
        for off in [16, 23] {
            e.mov_imm64(Rax, i64::from_le_bytes(*b"\0\x02\0\0\0ok\0"));
            e.store_mem(R15, off, Rax);
        }
        e.call_label(Label::Func(ir.entry.unwrap()));
        e.lea(Rsi, R15, 64);
        e.load_mem(Rdx, R15, 0);
        e.sub_rr(Rdx, Rsi);
        e.mov_imm64(Rdi, 1);
        e.mov_imm64(Rax, 1);
        e.code.extend([0x0f, 0x05]);
        e.mov_imm64(Rdi, 0);
        e.mov_imm64(Rax, 60);
        e.code.extend([0x0f, 0x05]);
        e.emit_function(ir.func(ir.entry.unwrap())).unwrap();
        e.emit_helpers(&h);
        // Replace the two IAT calls with Microsoft ABI stubs transferring one byte.
        for read in [true, false] {
            let stub = e.code.len();
            for fix in &e.iat_fixups {
                if matches!(
                    (read, fix.import),
                    (true, WinImport::ReadFile) | (false, WinImport::WriteFile)
                ) {
                    let at = fix.code_offset;
                    e.code[at - 2..at].copy_from_slice(&[0x90, 0xe8]);
                    e.code[at..at + 4].copy_from_slice(&((stub - at - 4) as i32).to_le_bytes());
                }
            }
            if read {
                e.code.extend([0x8a, 0x01, 0x88, 0x02]); // [rdx] = byte [rcx]
            } else {
                e.code.extend([0x8a, 0x02, 0x88, 0x01]); // [rcx] = byte [rdx]
            }
            e.lea(Rcx, Rcx, 1);
            e.store_mem(R15, if read { 8 } else { 0 }, Rcx);
            e.mov_imm64(Rax, 1);
            e.store_mem(R9, 0, Rax);
            e.code.push(0xc3);
        }
        let out = execute_pe_code(e);
        assert!(out.status.success());
        let mut expected = Vec::new();
        for arg in ["hello", "ok"] {
            expected.extend(b"\x0c\0\0\0clarity:data\x06\0\0\0blake3\x04\x01\x04");
            expected.extend((arg.len() as u32).to_le_bytes());
            expected.extend(arg.as_bytes());
        }
        assert_eq!(out.stdout, expected);
    }

    #[test]
    fn pe_host_imports_and_proof() {
        use crate::backend::x86_64::tests::source;
        for ffi in [false, true] {
            let code = if ffi {
                r#"from "clarity:data" use { blake3 }
from c "msvcrt.dll" {
    function strlen(s: Text) returns Whole
}
function main() {
    print(strlen(blake3("hello")))
}"#
            } else {
                r#"from "clarity:data" use { blake3 }
function main() {
    print(blake3("hello"))
}"#
            };
            let pe = emit_pe64(&source(code), Some(b"host-cert")).unwrap();
            assert_eq!(read_pe_proof_certificate(&pe).unwrap(), b"host-cert");
            let word = |i: usize| u32::from_le_bytes(pe[i..i + 4].try_into().unwrap()) as usize;
            let opt = word(60) + 24;
            assert_eq!(&pe[opt..opt + 2], &0x20bu16.to_le_bytes());
            let section = opt + 240 + 40;
            let raw = |rva: usize| word(section + 20) + (rva - word(section + 12));
            let directory = raw(word(opt + 120));
            assert_eq!(
                read_cstr(&pe, raw(word(directory + 12))).unwrap(),
                "KERNEL32.dll"
            );
            let iat = raw(word(directory + 16));
            let names: Vec<_> = (0..)
                .map(|i| word(iat + 8 * i))
                .take_while(|rva| *rva != 0)
                .map(|rva| read_cstr(&pe, raw(rva) + 2).unwrap())
                .collect();
            for name in [
                "CreatePipe",
                "SetHandleInformation",
                "CreateProcessA",
                "ReadFile",
                "WriteFile",
                "CloseHandle",
                "GetEnvironmentVariableA",
            ] {
                assert!(names.iter().any(|entry| entry == name), "{name}");
            }
            if ffi {
                assert_eq!(
                    read_cstr(&pe, raw(word(directory + 32))).unwrap(),
                    "msvcrt.dll"
                );
                assert_eq!(
                    read_cstr(&pe, raw(word(raw(word(directory + 36)))) + 2).unwrap(),
                    "strlen"
                );
            }
        }
    }

    fn callback_program() -> IrProgram {
        use IrType::{Bool, Float, Int, Ptr, Str};
        let mut ir = crate::backend::x86_64::tests::source("function main() {}");
        ir.strings = vec!["abc".into()];
        let flagged = C::Struct(vec![C::Bool, C::Int, C::Str]);
        let params = vec![
            C::Float,
            C::Struct(vec![C::Bool]),
            C::Struct(vec![C::Int; 2]),
            C::Struct(vec![C::Float; 3]),
            flagged.clone(),
        ];
        let mut callback = ir.functions[0].clone();
        callback.id = FuncId(1);
        callback.name = "echo".into();
        callback.vreg_types = vec![Float, Ptr, Ptr, Ptr, Ptr];
        callback.params = callback
            .vreg_types
            .iter()
            .map(|&ty| ("p".into(), ty))
            .collect();
        callback.param_vregs = (0..5).map(VReg).collect();
        callback.return_type = Ptr;
        callback.blocks[0].term = IrTerminator::Return(Some(VReg(4)));
        ir.functions.push(callback);
        let main = &mut ir.functions[0];
        main.return_type = Ptr;
        main.vreg_types = vec![Float, Bool, Int, Str, Ptr, Ptr, Ptr, Ptr, Ptr, Ptr];
        let mut types = params.clone();
        types.push(C::Callback {
            params: params.clone(),
            ret: Box::new(flagged.clone()),
        });
        main.blocks[0].insts = vec![
            IrInst::ConstFloat {
                dst: VReg(0),
                bits: 2.5f64.to_bits(),
            },
            IrInst::ConstBool {
                dst: VReg(1),
                value: true,
            },
            IrInst::ConstInt {
                dst: VReg(2),
                value: 37,
            },
            IrInst::ConstStr {
                dst: VReg(3),
                str_id: 0,
            },
            IrInst::AllocRecord {
                dst: VReg(4),
                fields: vec![VReg(1)],
            },
            IrInst::AllocRecord {
                dst: VReg(5),
                fields: vec![VReg(2); 2],
            },
            IrInst::AllocRecord {
                dst: VReg(6),
                fields: vec![VReg(0); 3],
            },
            IrInst::AllocRecord {
                dst: VReg(7),
                fields: vec![VReg(1), VReg(2), VReg(3)],
            },
            IrInst::CCallbackPtr {
                dst: VReg(8),
                func: FuncId(1),
                param_types: params,
                ret_type: flagged.clone(),
            },
            IrInst::CCall {
                dst: Some(VReg(9)),
                library: "demo.dll".into(),
                symbol: "invoke".into(),
                arg_types: vec![Float, Ptr, Ptr, Ptr, Ptr, Ptr],
                ret_type: Ptr,
                c_arg_types: types,
                c_ret_type: Some(flagged),
                variadic_fixed: None,
                args: vec![VReg(0), VReg(4), VReg(5), VReg(6), VReg(7), VReg(8)],
            },
        ];
        main.blocks[0].term = IrTerminator::Return(Some(VReg(9)));
        ir
    }

    #[test]
    fn pe_callback_sections() {
        let ir = callback_program();
        for proof in [None, Some(b"proof".as_slice())] {
            let image = emit_pe64(&ir, proof).unwrap();
            assert_eq!(read_pe_proof_certificate(&image).as_deref(), proof);
            let section = DOS_HEADER_SIZE + 24 + 240 + 40 * (2 + usize::from(proof.is_some()));
            assert_eq!(&image[section..section + 8], b".data\0\0\0");
            assert_eq!(
                u32::from_le_bytes(read_bytes(&image, section + 36).unwrap()),
                0xc0000080
            );
            assert!(image.windows(7).any(|w| w == b"invoke\0"));
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn execute_win64_variadic_memory() {
        use IrType::{Float, Int, Ptr, Str, Void};
        let mut ir = crate::backend::x86_64::tests::source("function main() {}");
        let f = &mut ir.functions[0];
        let ptr = VReg(0);
        f.params = vec![("buffer".into(), Ptr)];
        f.param_vregs = vec![ptr];
        f.return_type = Str;
        f.vreg_types = vec![Ptr, Float, Float, Int, Int, Int, Int, Str, Float];
        let bits = (-3.25f64).to_bits();
        f.blocks[0].insts = vec![
            IrInst::ConstFloat { dst: VReg(1), bits },
            IrInst::CMemWrite {
                ptr,
                val: VReg(1),
                width: CMemWidth::F64,
            },
            IrInst::CMemRead {
                dst: VReg(2),
                ptr,
                width: CMemWidth::F64,
            },
            IrInst::ConstInt {
                dst: VReg(3),
                value: 0x636261,
            },
            IrInst::CMemWrite {
                ptr,
                val: VReg(3),
                width: CMemWidth::I64,
            },
            IrInst::CMemRead {
                dst: VReg(4),
                ptr,
                width: CMemWidth::I64,
            },
            IrInst::ConstInt {
                dst: VReg(5),
                value: 0x1ff,
            },
            IrInst::CMemWrite {
                ptr,
                val: VReg(5),
                width: CMemWidth::U8,
            },
            IrInst::CMemRead {
                dst: VReg(6),
                ptr,
                width: CMemWidth::U8,
            },
            IrInst::ConstFloat {
                dst: VReg(8),
                bits: 7.5f64.to_bits(),
            },
            IrInst::CCall {
                dst: None,
                library: "demo".into(),
                symbol: "check".into(),
                args: vec![ptr, VReg(4), VReg(6), VReg(2), VReg(8), ptr, VReg(4)],
                arg_types: vec![Ptr, Int, Int, Float, Float, Ptr, Int],
                ret_type: Void,
                c_arg_types: vec![
                    C::Ptr,
                    C::Int,
                    C::Int,
                    C::Float,
                    C::Float,
                    C::Struct(vec![]),
                    C::Int,
                ],
                c_ret_type: None,
                variadic_fixed: Some(3),
            },
            IrInst::CMemWrite {
                ptr,
                val: VReg(4),
                width: CMemWidth::I64,
            },
            IrInst::CReadCStr { dst: VReg(7), ptr },
        ];
        f.blocks[0].term = IrTerminator::Return(Some(VReg(7)));
        let h = RuntimeNeeds::used_by(&ir, NativeTarget::Pe64).unwrap();
        let mut e = PeEmitter::new(&ir, &h);
        e.sub_rsp(65536);
        e.mov_rr(R15, Rsp);
        e.lea(R12, R15, 32);
        e.lea(R13, R15, 64000);
        e.lea(Rax, R15, 1);
        e.push(Rax);
        e.call_label(Label::Func(ir.entry.unwrap()));
        e.load_mem(Rdx, Rax, 0);
        e.lea(Rsi, Rax, 8);
        e.mov_imm64(Rdi, 1);
        e.mov_imm64(Rax, 1);
        e.code.extend([0x0f, 0x05]);
        e.mov_imm64(Rdi, 0);
        e.mov_imm64(Rax, 60);
        e.code.extend([0x0f, 0x05]);
        e.emit_function(&ir.functions[0]).unwrap();
        e.emit_helpers(&h);
        // Redirect the IAT call to a local Win64 callee in the ELF harness.
        let at = e.ext_iat_fixups[0].code_offset;
        let rel = (e.code.len() - at - 4) as i32;
        e.code[at - 2..at].copy_from_slice(&[0x90, 0xe8]);
        e.code[at..at + 4].copy_from_slice(&rel.to_le_bytes());
        let fail = e.local();
        let check = |e: &mut PeEmitter, reg, expected| {
            e.mov_imm64(R10, expected);
            e.cmp_rr(reg, R10);
            e.jcc(0x85, fail);
        };
        check(&mut e, Rdx, 0x636261);
        check(&mut e, R8, 255);
        e.load_mem(Rax, Rcx, 0);
        check(&mut e, Rax, 0x6362ff);
        check(&mut e, R9, bits as i64);
        e.float_slot(3, false);
        check(&mut e, Rax, bits as i64);
        e.load_mem(Rax, Rsp, 40);
        check(&mut e, Rax, 7.5f64.to_bits() as i64);
        e.load_mem(Rax, Rsp, 56);
        check(&mut e, Rax, 0x636261);
        e.code.push(0xc3);
        e.bind(fail);
        e.code.extend([0x0f, 0x0b]);
        let out = execute_pe_code(e);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"abc");
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn execute_win64_struct_callback() {
        let ir = callback_program();
        let h = RuntimeNeeds::used_by(&ir, NativeTarget::Pe64).unwrap();
        let mut e = PeEmitter::new(&ir, &h);
        e.sub_rsp(65536);
        e.mov_rr(R15, Rsp);
        e.lea(R12, R15, 32);
        e.lea(R13, R15, 64000);
        e.callback_state(true);
        e.call_label(Label::Func(ir.entry.unwrap()));
        let fail = e.local();
        let check = |e: &mut PeEmitter, r: Reg, value: i64| {
            e.mov_imm64(R10, value);
            e.cmp_rr(r, R10);
            e.jcc(0x85, fail);
        };
        e.load_mem(Rcx, Rax, 0);
        check(&mut e, Rcx, 1);
        e.load_mem(Rcx, Rax, 8);
        check(&mut e, Rcx, 37);
        e.load_mem(Rcx, Rax, 16);
        e.load_mem(Rdx, Rcx, 0);
        check(&mut e, Rdx, 3);
        // Initial records and C string, callback records and both strings,
        // then the returned record and its decoded string.
        e.sub_rr(R12, R15);
        check(&mut e, R12, 32 + 72 + 8 + 72 + 16 + 8 + 24 + 16);
        e.lea(Rsi, Rcx, 8);
        e.mov_imm64(Rax, -256);
        e.c_scalar(&C::Bool, false);
        check(&mut e, Rax, 0);
        e.mov_imm64(Rdi, 1);
        e.mov_imm64(Rax, 1);
        e.code.extend([0x0f, 0x05]);
        e.mov_imm64(Rdi, 0);
        e.mov_imm64(Rax, 60);
        e.code.extend([0x0f, 0x05]);
        e.bind(fail);
        e.code.extend([0x0f, 0x0b]);
        for f in &ir.functions {
            e.emit_function(f).unwrap();
        }
        e.emit_callbacks();
        e.emit_helpers(&h);
        // Use the stack arena for the PE writable section in the ELF harness.
        for &at in &e.state_refs {
            e.code[at - 3..at + 4].copy_from_slice(&[0x4d, 0x89, 0xfa, 0x90, 0x90, 0x90, 0x90]);
        }
        // Replace the IAT entry with a Win64 stub. Verify the shifted slots
        // independently, then tail-call the supplied function pointer.
        let at = e.ext_iat_fixups[0].code_offset;
        let rel = (e.code.len() - at - 4) as i32;
        e.code[at - 2..at].copy_from_slice(&[0x90, 0xe8]);
        e.code[at..at + 4].copy_from_slice(&rel.to_le_bytes());
        e.float_slot(1, false);
        check(&mut e, Rax, 2.5f64.to_bits() as i64);
        check(&mut e, R8, 1);
        e.load_mem(Rax, R9, 8);
        check(&mut e, Rax, 37);
        e.load_mem(Rax, Rsp, 40);
        e.load_mem(Rax, Rax, 16);
        check(&mut e, Rax, 2.5f64.to_bits() as i64);
        e.load_mem(Rax, Rsp, 56);
        e.code.extend([0xff, 0xe0]);
        let out = execute_pe_code(e);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"abc");
    }

    #[test]
    fn pe64_external_dll_c_ffi_import_table() {
        let ir = crate::backend::x86_64::tests::source(
            r#"
from c "msvcrt.dll" {
    function strlen(s: Text) returns Whole
    function sqrt(x: Decimal) returns Decimal
}

function main() {
    let n = strlen("clarity")
    let r = sqrt(9.0)
    print(n)
    print(r)
}
"#,
        );
        let pe = emit_pe64(&ir, Some(b"pe-ffi-cert")).expect("emit PE64 with external DLL");
        assert!(pe.starts_with(b"MZ"));
        assert_eq!(
            read_pe_proof_certificate(&pe).as_deref(),
            Some(b"pe-ffi-cert".as_slice())
        );
        assert!(
            pe.windows(b"msvcrt.dll\0".len())
                .any(|w| w == b"msvcrt.dll\0")
        );
        assert!(pe.windows(b"strlen\0".len()).any(|w| w == b"strlen\0"));
        assert!(pe.windows(b"sqrt\0".len()).any(|w| w == b"sqrt\0"));
    }
}
