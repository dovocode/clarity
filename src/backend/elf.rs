//! Static and dynamic Linux ELF64 images. File offsets map directly to addresses relative to BASE.

use super::x86_64::CompiledX86_64;

pub const CLARITY_NOTE_NAME: &str = "CLARITY";
pub const CLARITY_NOTE_TYPE_PROOF: u32 = 0x434C_5046;

const BASE: u64 = 0x400000;
const HEADER: usize = 64;
const PHDR: usize = 56;
const LOAD: u32 = 1;
const DYNAMIC: u32 = 2;
const INTERP: u32 = 3;
const NOTE: u32 = 4;
const PHDR_TYPE: u32 = 6;
const PAGE: usize = 4096;
const INTERP_PATH: &[u8] = b"/lib64/ld-linux-x86-64.so.2\0";

fn segment_aligned(
    out: &mut Vec<u8>,
    kind: u32,
    flags: u32,
    start: usize,
    len: usize,
    align: usize,
) {
    out.extend(kind.to_le_bytes());
    out.extend(flags.to_le_bytes());
    let addr = BASE + start as u64;
    for value in [
        start as u64,
        addr,
        addr,
        len as u64,
        len as u64,
        align as u64,
    ] {
        out.extend(value.to_le_bytes());
    }
}

fn segment(out: &mut Vec<u8>, kind: u32, flags: u32, start: usize, len: usize) {
    let align = if kind == NOTE { 4 } else { PAGE };
    segment_aligned(out, kind, flags, start, len, align);
}

fn build_note_payload(proof_cert: Option<&[u8]>) -> Vec<u8> {
    let mut payload = Vec::new();
    if let Some(cert) = proof_cert {
        payload.extend(((CLARITY_NOTE_NAME.len() + 1) as u32).to_le_bytes());
        payload.extend(
            u32::try_from(cert.len())
                .expect("ELF note exceeds 4 GiB")
                .to_le_bytes(),
        );
        payload.extend(CLARITY_NOTE_TYPE_PROOF.to_le_bytes());
        payload.extend(CLARITY_NOTE_NAME.as_bytes());
        payload.push(0);
        payload.extend(cert);
        payload.resize(payload.len().next_multiple_of(4), 0);
    }
    payload
}

pub fn emit_elf64(compiled: &CompiledX86_64, proof_cert: Option<&[u8]>) -> Vec<u8> {
    if !compiled.c_imports.is_empty() || compiled.has_c_callbacks {
        return emit_elf64_dynamic(compiled, proof_cert);
    }
    let count = 1 + usize::from(proof_cert.is_some());
    let code = (HEADER + PHDR * count).next_multiple_of(32);
    let code_end = code + compiled.code.len();
    let data = code_end.next_multiple_of(8);
    let note = (data + compiled.rodata.len()).next_multiple_of(4);
    let payload = build_note_payload(proof_cert);

    let mut out = b"\x7fELF\x02\x01\x01".to_vec();
    out.resize(16, 0);
    out.extend(2u16.to_le_bytes()); // ET_EXEC
    out.extend(62u16.to_le_bytes());
    out.extend(1u32.to_le_bytes());
    out.extend((BASE + (code + compiled.entry_offset) as u64).to_le_bytes());
    out.extend((HEADER as u64).to_le_bytes());
    out.extend([0; 12]); // No section table or architecture flags.
    for field in [HEADER, PHDR, count, 0, 0, 0] {
        out.extend((field as u16).to_le_bytes());
    }
    segment(&mut out, LOAD, 5, 0, note + payload.len());
    if proof_cert.is_some() {
        segment(&mut out, NOTE, 4, note, payload.len());
    }
    out.resize(code, 0);
    out.extend(&compiled.code);
    let mut patch = |offset: usize, target: usize| {
        let start = code + offset;
        out[start..start + 8].copy_from_slice(&(BASE + target as u64).to_le_bytes());
    };
    for f in &compiled.code_fixups {
        patch(f.code_offset, code + f.target_code_offset);
    }
    for f in &compiled.rodata_fixups {
        patch(f.code_offset, data + f.rodata_offset);
    }
    out.resize(data, 0);
    out.extend(&compiled.rodata);
    out.resize(note, 0);
    out.extend(payload);
    out
}

fn emit_elf64_dynamic(compiled: &CompiledX86_64, proof_cert: Option<&[u8]>) -> Vec<u8> {
    let n = compiled.c_imports.len();
    let mut unique_libs: Vec<&str> = Vec::new();
    for imp in &compiled.c_imports {
        if !unique_libs.contains(&imp.library.as_str()) {
            unique_libs.push(&imp.library);
        }
    }

    // Build .dynstr: NUL + unique library names + symbol names.
    let mut dynstr = vec![0u8];
    let mut lib_offs = Vec::with_capacity(unique_libs.len());
    for lib in &unique_libs {
        lib_offs.push(dynstr.len() as u32);
        dynstr.extend(lib.as_bytes());
        dynstr.push(0);
    }
    let mut sym_offs = Vec::with_capacity(n);
    for imp in &compiled.c_imports {
        sym_offs.push(dynstr.len() as u32);
        dynstr.extend(imp.symbol.as_bytes());
        dynstr.push(0);
    }

    let phnum = 5 + usize::from(proof_cert.is_some());
    let interp_off = HEADER + PHDR * phnum;
    let dynstr_off = interp_off + INTERP_PATH.len();
    let dynsym_off = (dynstr_off + dynstr.len()).next_multiple_of(8);
    let dynsym_len = (1 + n) * 24;
    let hash_off = (dynsym_off + dynsym_len).next_multiple_of(4);
    let hash_len = (3 + 1 + n) * 4;
    let rela_off = (hash_off + hash_len).next_multiple_of(8);
    let rela_len = n * 24;
    let code_off = (rela_off + rela_len).next_multiple_of(32);
    let rodata_off = (code_off + compiled.code.len()).next_multiple_of(8);
    let note_off = (rodata_off + compiled.rodata.len()).next_multiple_of(4);
    let payload = build_note_payload(proof_cert);
    let rx_end = note_off + payload.len();

    // RW segment on next page: .dynamic followed by .got (8 bytes per CImport).
    let rw_off = rx_end.next_multiple_of(PAGE);
    let dynamic_off = rw_off;
    let dynamic_entries = unique_libs.len() + 10; // DT_NEEDED* + 9 tags + DT_NULL
    let dynamic_len = dynamic_entries * 16;
    let got_off = dynamic_off + dynamic_len;
    let got_len = n * 8;
    let cb_state_len = if compiled.has_c_callbacks { 16 } else { 0 };
    let rw_len = dynamic_len + got_len + cb_state_len;
    let got_vaddr = BASE + got_off as u64;
    let cb_state_vaddr = got_vaddr + got_len as u64;

    let mut out = b"\x7fELF\x02\x01\x01".to_vec();
    out.resize(16, 0);
    out.extend(2u16.to_le_bytes()); // ET_EXEC
    out.extend(62u16.to_le_bytes()); // EM_X86_64
    out.extend(1u32.to_le_bytes()); // EV_CURRENT
    out.extend((BASE + (code_off + compiled.entry_offset) as u64).to_le_bytes());
    out.extend((HEADER as u64).to_le_bytes());
    out.extend([0; 12]);
    for field in [HEADER, PHDR, phnum, 0, 0, 0] {
        out.extend((field as u16).to_le_bytes());
    }

    // Program headers: PT_PHDR, PT_INTERP, PT_LOAD (RX), PT_LOAD (RW), PT_DYNAMIC, [PT_NOTE].
    segment_aligned(&mut out, PHDR_TYPE, 4, HEADER, PHDR * phnum, 8);
    segment_aligned(&mut out, INTERP, 4, interp_off, INTERP_PATH.len(), 1);
    segment_aligned(&mut out, LOAD, 5, 0, rx_end, PAGE);
    segment_aligned(&mut out, LOAD, 6, rw_off, rw_len, PAGE);
    segment_aligned(&mut out, DYNAMIC, 6, dynamic_off, dynamic_len, 8);
    if proof_cert.is_some() {
        segment_aligned(&mut out, NOTE, 4, note_off, payload.len(), 4);
    }

    // .interp
    debug_assert_eq!(out.len(), interp_off);
    out.extend(INTERP_PATH);
    // .dynstr
    debug_assert_eq!(out.len(), dynstr_off);
    out.extend(&dynstr);
    // .dynsym
    out.resize(dynsym_off, 0);
    out.extend([0u8; 24]); // STN_UNDEF
    for &st_name in &sym_offs {
        out.extend(st_name.to_le_bytes());
        out.push(0x12); // STB_GLOBAL | STT_FUNC
        out.push(0); // STV_DEFAULT
        out.extend(0u16.to_le_bytes()); // SHN_UNDEF
        out.extend(0u64.to_le_bytes()); // st_value
        out.extend(0u64.to_le_bytes()); // st_size
    }
    // .hash (SysV: nbucket=1, nchain=1+n, bucket[0]=0, chain[0..=n]=0)
    out.resize(hash_off, 0);
    out.extend(1u32.to_le_bytes());
    out.extend(((1 + n) as u32).to_le_bytes());
    out.resize(hash_off + hash_len, 0);
    // .rela.dyn (R_X86_64_GLOB_DAT = 6)
    out.resize(rela_off, 0);
    for i in 0..n {
        let r_offset = got_vaddr + (i as u64) * 8;
        let r_info = (((i as u64) + 1) << 32) | 6u64;
        out.extend(r_offset.to_le_bytes());
        out.extend(r_info.to_le_bytes());
        out.extend(0i64.to_le_bytes());
    }
    // .text
    out.resize(code_off, 0);
    out.extend(&compiled.code);
    for f in &compiled.code_fixups {
        let start = code_off + f.code_offset;
        let target = BASE + (code_off + f.target_code_offset) as u64;
        out[start..start + 8].copy_from_slice(&target.to_le_bytes());
    }
    for f in &compiled.rodata_fixups {
        let start = code_off + f.code_offset;
        let target = BASE + (rodata_off + f.rodata_offset) as u64;
        out[start..start + 8].copy_from_slice(&target.to_le_bytes());
    }
    for f in &compiled.got_fixups {
        let start = code_off + f.code_offset;
        let target = got_vaddr + (f.import_idx as u64) * 8;
        out[start..start + 8].copy_from_slice(&target.to_le_bytes());
    }
    for &cb_off in &compiled.cb_state_fixups {
        let start = code_off + cb_off;
        out[start..start + 8].copy_from_slice(&cb_state_vaddr.to_le_bytes());
    }
    // .rodata
    out.resize(rodata_off, 0);
    out.extend(&compiled.rodata);
    // .note.clarity
    out.resize(note_off, 0);
    out.extend(payload);
    debug_assert_eq!(out.len(), rx_end);

    // RW segment: .dynamic + .got
    out.resize(dynamic_off, 0);
    let push_dyn = |buf: &mut Vec<u8>, tag: i64, val: u64| {
        buf.extend(tag.to_le_bytes());
        buf.extend(val.to_le_bytes());
    };
    for &off in &lib_offs {
        push_dyn(&mut out, 1, off as u64); // DT_NEEDED
    }
    push_dyn(&mut out, 4, BASE + hash_off as u64); // DT_HASH
    push_dyn(&mut out, 5, BASE + dynstr_off as u64); // DT_STRTAB
    push_dyn(&mut out, 6, BASE + dynsym_off as u64); // DT_SYMTAB
    push_dyn(&mut out, 7, BASE + rela_off as u64); // DT_RELA
    push_dyn(&mut out, 8, rela_len as u64); // DT_RELASZ
    push_dyn(&mut out, 9, 24); // DT_RELAENT
    push_dyn(&mut out, 10, dynstr.len() as u64); // DT_STRSZ
    push_dyn(&mut out, 11, 24); // DT_SYMENT
    push_dyn(&mut out, 30, 8); // DT_FLAGS = DF_BIND_NOW
    push_dyn(&mut out, 0, 0); // DT_NULL
    debug_assert_eq!(out.len(), got_off);
    out.resize(got_off + got_len + cb_state_len, 0);
    out
}

fn read<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    bytes.get(at..)?.get(..N)?.try_into().ok()
}

fn offset(bytes: &[u8], at: usize) -> Option<usize> {
    u64::from_le_bytes(read(bytes, at)?).try_into().ok()
}

pub fn read_embedded_proof_certificate(elf_bytes: &[u8]) -> Option<Vec<u8>> {
    let header = elf_bytes.get(..HEADER)?;
    if !header.starts_with(b"\x7fELF\x02\x01\x01") {
        return None;
    }
    let stride = u16::from_le_bytes(read(header, 54)?) as usize;
    let count = u16::from_le_bytes(read(header, 56)?) as usize;
    if stride < PHDR {
        return None;
    }
    let table = elf_bytes
        .get(offset(header, 32)?..)?
        .get(..count.checked_mul(stride)?)?;
    for ph in table.chunks_exact(stride) {
        if u32::from_le_bytes(read(ph, 0)?) != NOTE {
            continue;
        }
        let mut notes = elf_bytes.get(offset(ph, 8)?..)?.get(..offset(ph, 32)?)?;
        while !notes.is_empty() {
            let namesz = u32::from_le_bytes(read(notes, 0)?) as usize;
            let descsz = u32::from_le_bytes(read(notes, 4)?) as usize;
            let kind = u32::from_le_bytes(read(notes, 8)?);
            let name = notes.get(12..)?.get(..namesz)?;
            let desc = notes
                .get(12..)?
                .get(namesz.checked_next_multiple_of(4)?..)?;
            notes = desc.get(descsz.checked_next_multiple_of(4)?..)?;
            if kind == CLARITY_NOTE_TYPE_PROOF
                && name.strip_suffix(&[0]) == Some(CLARITY_NOTE_NAME.as_bytes())
            {
                return Some(desc.get(..descsz)?.to_vec());
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::x86_64::{compile_x86_64, tests::example};

    #[test]
    fn compact_integer_print() {
        use crate::backend::{aarch64::*, pe::emit_pe64, x86_64::tests::print_42};
        let mut p = print_42(false);
        let x = compile_x86_64(&p).unwrap();
        let a = compile_aarch64(&p, Aarch64Os::Linux).unwrap();
        let macho = emit_macho_arm64(&compile_aarch64(&p, Aarch64Os::MacOs).unwrap(), None);
        let pe = emit_pe64(&p, None).unwrap();
        let elf = emit_elf64(&x, None);
        let arm = emit_elf64_aarch64(&a, None);
        eprintln!(
            "print_42 bytes: x86 {} arm {} Mach-O {} PE {}",
            elf.len(),
            arm.len(),
            macho.len(),
            pe.len()
        );
        assert_eq!(macho.len(), 16628);
        assert_eq!(pe.len(), 1536);
        for image in [&elf, &arm] {
            assert!(image.len() < 1024);
            assert_eq!(read(image, 56), Some(1u16.to_le_bytes()));
            assert_eq!(read(image, HEADER), Some(LOAD.to_le_bytes()));
            assert_eq!(read(image, HEADER + 4), Some(5u32.to_le_bytes()));
            assert_eq!(offset(image, HEADER + 32), Some(image.len()));
        }
        for image in [
            emit_elf64(&x, Some(b"cert")),
            emit_elf64_aarch64(&a, Some(b"cert")),
        ] {
            assert_eq!(read(&image, 56), Some(2u16.to_le_bytes()));
            assert_eq!(
                read_embedded_proof_certificate(&image).as_deref(),
                Some(b"cert".as_slice())
            );
        }
        assert!(x.rodata.is_empty() && a.rodata.is_empty());
        assert_eq!(x.code[0], 0xe8);
        // `_start` calls `main` then exits via Linux `SYS_exit_group` (231) so any
        // spawned worker-pool threads terminate cleanly with the process.
        assert_eq!(&x.code[5..14], &[0x31, 0xff, 0xb8, 231, 0, 0, 0, 0x0f, 5]);
        assert_eq!(x.code.windows(2).filter(|w| *w == [0x0f, 5]).count(), 2);
        assert!(!x.code.windows(2).any(|w| w == [0x0f, 0xa2]));
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let out = crate::backend::x86_64::tests::execute(&elf);
            assert_eq!(out.status.code(), Some(0));
            assert_eq!(out.stdout, b"42\n");
        }

        // Dead functions and their literals must leave every image unchanged.
        let mut dead = print_42(true).functions.remove(0);
        dead.id = crate::ir::FuncId(p.functions.len() as u32);
        dead.name = "unused".into();
        p.functions.push(dead);
        p.strings.push("dead literal".repeat(256));
        assert_eq!(emit_elf64(&compile_x86_64(&p).unwrap(), None), elf);
        assert_eq!(
            emit_elf64_aarch64(&compile_aarch64(&p, Aarch64Os::Linux).unwrap(), None),
            arm
        );
        assert_eq!(
            emit_macho_arm64(&compile_aarch64(&p, Aarch64Os::MacOs).unwrap(), None),
            macho
        );
        assert_eq!(emit_pe64(&p, None).unwrap(), pe);
    }

    #[test]
    fn proof_note_round_trip() {
        let compiled = compile_x86_64(&example()).unwrap();
        let image = emit_elf64(&compiled, Some(b"proof-payload"));
        eprintln!("ELF with proof {} bytes", image.len());
        assert_eq!(
            read_embedded_proof_certificate(&image),
            Some(b"proof-payload".to_vec())
        );
        assert_eq!(
            read_embedded_proof_certificate(&emit_elf64(&compiled, None)),
            None
        );
        for n in 0..image.len() {
            assert_eq!(read_embedded_proof_certificate(&image[..n]), None);
        }
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            use crate::backend::x86_64::tests::{EXPECTED, execute};
            let output = execute(&image);
            assert_eq!(output.status.code(), Some(0), "{output:?}");
            assert_eq!(output.stdout, EXPECTED.as_bytes());
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn dynamic_elf64_c_ffi_libc_and_libm_live() {
        use crate::backend::x86_64::tests::{execute, source};
        let ir = source(
            r#"
from c "libc.so.6" {
    function labs(x: Whole) returns Whole
    function strlen(s: Text) returns Whole
    function getpid() returns Whole
}
from c "libm.so.6" {
    function sqrt(x: Decimal) returns Decimal
    function pow(a: Decimal, b: Decimal) returns Decimal
}

function main() {
    let a = labs(-42)
    let len = strlen("clarity-ffi")
    let pid = getpid()
    let r = sqrt(81.0)
    let p = pow(2.0, 10.0)
    print(a)
    print(len)
    if pid > 0 {
        print("pid-ok")
    }
    print(r)
    print(p)
}
"#,
        );
        let compiled = compile_x86_64(&ir).expect("compile dynamic x86_64");
        assert_eq!(compiled.c_imports.len(), 5);
        let image = emit_elf64(&compiled, Some(b"ffi-proof-cert"));
        assert_eq!(
            read_embedded_proof_certificate(&image).as_deref(),
            Some(b"ffi-proof-cert".as_slice())
        );
        let out = execute(&image);
        assert_eq!(
            out.status.code(),
            Some(0),
            "stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "42\n11\npid-ok\n9\n1024\n"
        );
    }
}
