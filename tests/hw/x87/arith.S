/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/* x87 arithmetic, comparison and consumer-sequence stubs.  The discipline
 * is that of ops.S.
 *
 * Signature of every stub (System V):
 *   void stub(const void *in, void *out, uint32_t cw, uint16_t *sw);
 *             rdi=in          rsi=out    edx=cw       rcx=sw
 *
 * `in` holds the operands at 16-byte strides: a at in+0 (m80fp, or a 64-bit
 * integer for the u64 sequence), b at in+16 (m80fp for the register forms,
 * or the memory operand of the form under test: m32fp, m64fp, m16int,
 * m32int).  The register forms load ST(1) = b, then ST(0) = a.
 *
 * `out` receives the x87 registers left on the stack after the instruction,
 * stored with `fstp m80fp` in stack order: ST(0) at out+0, ST(1) at out+16
 * (or, for a sequence, its integer result at out+0), and, for fcomi and
 * fucomi, RFLAGS as read by pushfq at once after the instruction at out+32;
 * the tag word and status word after the stores at out+40 and out+42.
 *
 * Each stub saves the caller's control word and MXCSR, runs `fninit`,
 * loads `cw` with `fldcw`, loads its operands, presets the condition codes
 * C3, C1 and C0 to 1 (fnstenv, OR into the stored status word, fldenv; the
 * stored control word is the one just loaded), executes the instruction
 * under test, and at once stores the status word with `fnstsw` to *sw (and
 * for fcomi/fucomi RFLAGS), before anything else touches the x87 state.
 * The preset shows that the instruction writes C1 (cleared unless the
 * result was rounded up) and, for comparisons, C3 C2 C0; fcomi and fucomi
 * must leave C3 C2 C0 = 1 0 1 (their regular stubs preset only C3 and C0,
 * see below).  Then the registers left are stored, the
 * flags of each store ORed into *sw (STOREFLAGS, as in ops.S), so the stack
 * is empty on return; the caller's control word and MXCSR are restored.
 *
 * Every instruction under test is written as its opcode bytes, taken from
 * the SDM's opcode column (Vol. 2), not as an assembler mnemonic: in AT&T
 * syntax the GNU assembler swaps the fsub/fsubr and fdiv/fdivr mnemonics of
 * the `ST(i), ST(0)` forms.  The comment beside each gives the SDM's Intel
 * form.  ST(i) is ST(1) throughout.
 *
 * The status word read at once after the instruction also gives TOP
 * (bits 11-13): fninit leaves TOP = 0, each load decrements it and each pop
 * increments it, so TOP shows how many registers the instruction left.
 * Before returning, every stub stores its environment (STACKCHK): the tag
 * word and the status word after its stores, at out+40 and out+42, which
 * show that the stores emptied the stack.
 *
 * The `_late` stubs are the deliberately broken variant for fault
 * injection: they read the status word after the first result store, which
 * clears C1.  Stubs that leave no register have no store, and their late
 * variant is the same sequence.  The `_pop` stubs (end of file) are another:
 * each popping form replaced by the instruction that leaves the same value
 * in ST(0) with one pop fewer, and stores as if it had popped.
 */
        .text

#define PRO                       \
        subq    $72, %rsp;        \
        fnstcw  0(%rsp);          \
        stmxcsr 4(%rsp);          \
        fninit;                   \
        movw    %dx, 8(%rsp);     \
        fldcw   8(%rsp)

#define EPI                       \
        fldcw   0(%rsp);          \
        ldmxcsr 4(%rsp);          \
        addq    $72, %rsp;        \
        ret

/* C3 C1 C0 := 1 (status-word bits 14, 9, 8), all else unchanged.  The
 * 28-byte environment's status word is at offset 4. */
#define PRESETBITS 0x4300
#define PRESET                    \
        fnstenv 16(%rsp);         \
        orw     $PRESETBITS, 20(%rsp); \
        fldenv  16(%rsp)

#define HEAD(name)                \
        .globl name;              \
        .type name,@function;     \
name:   PRO

/* The stack after the stub's stores: fnstenv, then the tag word (offset 8
 * of the environment) to out+40 and the status word (offset 4, for TOP)
 * to out+42.  Every stub stores what it leaves, so the tag word must be
 * 0xFFFF (all empty) and TOP 0. */
#define STACKCHK                  \
        fnstenv 16(%rsp);         \
        movw    24(%rsp), %ax;    \
        movw    %ax, 40(%rsi);    \
        movw    20(%rsp), %ax;    \
        movw    %ax, 42(%rsi)

#define TAIL(name)                \
        STACKCHK;                 \
        EPI;                      \
        .size name, .-name

#define STOREFLAGS                \
        fnstsw  12(%rsp);         \
        movw    12(%rsp), %ax;    \
        andw    $0x00FF, %ax;     \
        orw     %ax, (%rcx)

#define LOAD2   fldt 16(%rdi); fldt (%rdi)
#define LOAD1   fldt (%rdi)

/* RFLAGS at once after the instruction (fnstsw does not change it). */
#define RFLAGS                    \
        pushfq;                   \
        popq    %rax;             \
        movq    %rax, 32(%rsi)

/* Memory operand [rdi + 16] for the opcode byte `op` and ModRM reg field
 * `r` (the SDM's `/r`): mod = 01, rm = 111 (rdi), disp8 = 0x10. */
#define MEM(op, r)  .byte op, 0x47 + 8 * (r), 0x10

/* An instruction leaving two registers. */
#define KEEP2(name, insn, fl)     \
        HEAD(x87_##name);         \
        LOAD2; PRESET;            \
        insn;                     \
        fnstsw  (%rcx);           \
        fl;                       \
        fstpt   (%rsi);           \
        STOREFLAGS;               \
        fstpt   16(%rsi);         \
        STOREFLAGS;               \
        TAIL(x87_##name);         \
        HEAD(x87_##name##_late);  \
        LOAD2; PRESET;            \
        insn;                     \
        fl;                       \
        fstpt   (%rsi);           \
        fnstsw  (%rcx);           \
        fstpt   16(%rsi);         \
        TAIL(x87_##name##_late)

/* An instruction leaving one register; `ld` loads one or two. */
#define KEEP1(name, ld, insn, fl) \
        HEAD(x87_##name);         \
        ld; PRESET;               \
        insn;                     \
        fnstsw  (%rcx);           \
        fl;                       \
        fstpt   (%rsi);           \
        STOREFLAGS;               \
        TAIL(x87_##name);         \
        HEAD(x87_##name##_late);  \
        ld; PRESET;               \
        insn;                     \
        fl;                       \
        fstpt   (%rsi);           \
        fnstsw  (%rcx);           \
        TAIL(x87_##name##_late)

/* An instruction leaving no register (it pops what was loaded). */
#define KEEP0(name, ld, insn)     \
        HEAD(x87_##name);         \
        ld; PRESET;               \
        insn;                     \
        fnstsw  (%rcx);           \
        TAIL(x87_##name);         \
        HEAD(x87_##name##_late);  \
        ld; PRESET;               \
        insn;                     \
        fnstsw  (%rcx);           \
        TAIL(x87_##name##_late)

#define NOFL


/* The instructions under test, as opcode bytes (SDM Vol. 2 opcode column).
 * Register forms with i = 1; memory forms on [rdi + 16]. */
#define I_fadd_st0i .byte 0xD8, 0xC1 /* FADD ST(0), ST(1): D8 C0+i */
#define I_fadd_sti0 .byte 0xDC, 0xC1 /* FADD ST(1), ST(0): DC C0+i */
#define I_faddp .byte 0xDE, 0xC1 /* FADDP ST(1), ST(0): DE C0+i */
#define I_fadd_m32 MEM(0xD8, 0) /* FADD m32fp: D8 /0 */
#define I_fadd_m64 MEM(0xDC, 0) /* FADD m64fp: DC /0 */
#define I_fiadd_m16 MEM(0xDE, 0) /* FIADD m16int: DE /0 */
#define I_fiadd_m32 MEM(0xDA, 0) /* FIADD m32int: DA /0 */
#define I_fmul_st0i .byte 0xD8, 0xC9 /* FMUL ST(0), ST(1): D8 C8+i */
#define I_fmul_sti0 .byte 0xDC, 0xC9 /* FMUL ST(1), ST(0): DC C8+i */
#define I_fmulp .byte 0xDE, 0xC9 /* FMULP ST(1), ST(0): DE C8+i */
#define I_fmul_m32 MEM(0xD8, 1) /* FMUL m32fp: D8 /1 */
#define I_fmul_m64 MEM(0xDC, 1) /* FMUL m64fp: DC /1 */
#define I_fimul_m16 MEM(0xDE, 1) /* FIMUL m16int: DE /1 */
#define I_fimul_m32 MEM(0xDA, 1) /* FIMUL m32int: DA /1 */
#define I_fsub_st0i .byte 0xD8, 0xE1 /* FSUB ST(0), ST(1): D8 E0+i */
#define I_fsub_sti0 .byte 0xDC, 0xE9 /* FSUB ST(1), ST(0): DC E8+i */
#define I_fsubp .byte 0xDE, 0xE9 /* FSUBP ST(1), ST(0): DE E8+i */
#define I_fsub_m32 MEM(0xD8, 4) /* FSUB m32fp: D8 /4 */
#define I_fsub_m64 MEM(0xDC, 4) /* FSUB m64fp: DC /4 */
#define I_fisub_m16 MEM(0xDE, 4) /* FISUB m16int: DE /4 */
#define I_fisub_m32 MEM(0xDA, 4) /* FISUB m32int: DA /4 */
#define I_fsubr_st0i .byte 0xD8, 0xE9 /* FSUBR ST(0), ST(1): D8 E8+i */
#define I_fsubr_sti0 .byte 0xDC, 0xE1 /* FSUBR ST(1), ST(0): DC E0+i */
#define I_fsubrp .byte 0xDE, 0xE1 /* FSUBRP ST(1), ST(0): DE E0+i */
#define I_fsubr_m32 MEM(0xD8, 5) /* FSUBR m32fp: D8 /5 */
#define I_fsubr_m64 MEM(0xDC, 5) /* FSUBR m64fp: DC /5 */
#define I_fisubr_m16 MEM(0xDE, 5) /* FISUBR m16int: DE /5 */
#define I_fisubr_m32 MEM(0xDA, 5) /* FISUBR m32int: DA /5 */
#define I_fdiv_st0i .byte 0xD8, 0xF1 /* FDIV ST(0), ST(1): D8 F0+i */
#define I_fdiv_sti0 .byte 0xDC, 0xF9 /* FDIV ST(1), ST(0): DC F8+i */
#define I_fdivp .byte 0xDE, 0xF9 /* FDIVP ST(1), ST(0): DE F8+i */
#define I_fdiv_m32 MEM(0xD8, 6) /* FDIV m32fp: D8 /6 */
#define I_fdiv_m64 MEM(0xDC, 6) /* FDIV m64fp: DC /6 */
#define I_fidiv_m16 MEM(0xDE, 6) /* FIDIV m16int: DE /6 */
#define I_fidiv_m32 MEM(0xDA, 6) /* FIDIV m32int: DA /6 */
#define I_fdivr_st0i .byte 0xD8, 0xF9 /* FDIVR ST(0), ST(1): D8 F8+i */
#define I_fdivr_sti0 .byte 0xDC, 0xF1 /* FDIVR ST(1), ST(0): DC F0+i */
#define I_fdivrp .byte 0xDE, 0xF1 /* FDIVRP ST(1), ST(0): DE F0+i */
#define I_fdivr_m32 MEM(0xD8, 7) /* FDIVR m32fp: D8 /7 */
#define I_fdivr_m64 MEM(0xDC, 7) /* FDIVR m64fp: DC /7 */
#define I_fidivr_m16 MEM(0xDE, 7) /* FIDIVR m16int: DE /7 */
#define I_fidivr_m32 MEM(0xDA, 7) /* FIDIVR m32int: DA /7 */
#define I_fsqrt .byte 0xD9, 0xFA /* FSQRT: D9 FA */
#define I_frndint .byte 0xD9, 0xFC /* FRNDINT: D9 FC */
#define I_ftst .byte 0xD9, 0xE4 /* FTST: D9 E4 */
#define I_fcom_st1 .byte 0xD8, 0xD1 /* FCOM ST(1): D8 D0+i */
#define I_fcomp_st1 .byte 0xD8, 0xD9 /* FCOMP ST(1): D8 D8+i */
#define I_fcompp .byte 0xDE, 0xD9 /* FCOMPP: DE D9 */
#define I_fcom_m32 MEM(0xD8, 2) /* FCOM m32fp: D8 /2 */
#define I_fcom_m64 MEM(0xDC, 2) /* FCOM m64fp: DC /2 */
#define I_fcomp_m32 MEM(0xD8, 3) /* FCOMP m32fp: D8 /3 */
#define I_fcomp_m64 MEM(0xDC, 3) /* FCOMP m64fp: DC /3 */
#define I_fucom_st1 .byte 0xDD, 0xE1 /* FUCOM ST(1): DD E0+i */
#define I_fucomp_st1 .byte 0xDD, 0xE9 /* FUCOMP ST(1): DD E8+i */
#define I_fucompp .byte 0xDA, 0xE9 /* FUCOMPP: DA E9 */
#define I_fcomi .byte 0xDB, 0xF1 /* FCOMI ST(0), ST(1): DB F0+i */
#define I_fcomip .byte 0xDF, 0xF1 /* FCOMIP ST(0), ST(1): DF F0+i */
#define I_fucomi .byte 0xDB, 0xE9 /* FUCOMI ST(0), ST(1): DB E8+i */
#define I_fucomip .byte 0xDF, 0xE9 /* FUCOMIP ST(0), ST(1): DF E8+i */

        KEEP2(fadd_st0i, I_fadd_st0i, NOFL)
        KEEP2(fadd_sti0, I_fadd_sti0, NOFL)
        KEEP1(faddp, LOAD2, I_faddp, NOFL)
        KEEP1(fadd_m32, LOAD1, I_fadd_m32, NOFL)
        KEEP1(fadd_m64, LOAD1, I_fadd_m64, NOFL)
        KEEP1(fiadd_m16, LOAD1, I_fiadd_m16, NOFL)
        KEEP1(fiadd_m32, LOAD1, I_fiadd_m32, NOFL)
        KEEP2(fmul_st0i, I_fmul_st0i, NOFL)
        KEEP2(fmul_sti0, I_fmul_sti0, NOFL)
        KEEP1(fmulp, LOAD2, I_fmulp, NOFL)
        KEEP1(fmul_m32, LOAD1, I_fmul_m32, NOFL)
        KEEP1(fmul_m64, LOAD1, I_fmul_m64, NOFL)
        KEEP1(fimul_m16, LOAD1, I_fimul_m16, NOFL)
        KEEP1(fimul_m32, LOAD1, I_fimul_m32, NOFL)
        KEEP2(fsub_st0i, I_fsub_st0i, NOFL)
        KEEP2(fsub_sti0, I_fsub_sti0, NOFL)
        KEEP1(fsubp, LOAD2, I_fsubp, NOFL)
        KEEP1(fsub_m32, LOAD1, I_fsub_m32, NOFL)
        KEEP1(fsub_m64, LOAD1, I_fsub_m64, NOFL)
        KEEP1(fisub_m16, LOAD1, I_fisub_m16, NOFL)
        KEEP1(fisub_m32, LOAD1, I_fisub_m32, NOFL)
        KEEP2(fsubr_st0i, I_fsubr_st0i, NOFL)
        KEEP2(fsubr_sti0, I_fsubr_sti0, NOFL)
        KEEP1(fsubrp, LOAD2, I_fsubrp, NOFL)
        KEEP1(fsubr_m32, LOAD1, I_fsubr_m32, NOFL)
        KEEP1(fsubr_m64, LOAD1, I_fsubr_m64, NOFL)
        KEEP1(fisubr_m16, LOAD1, I_fisubr_m16, NOFL)
        KEEP1(fisubr_m32, LOAD1, I_fisubr_m32, NOFL)
        KEEP2(fdiv_st0i, I_fdiv_st0i, NOFL)
        KEEP2(fdiv_sti0, I_fdiv_sti0, NOFL)
        KEEP1(fdivp, LOAD2, I_fdivp, NOFL)
        KEEP1(fdiv_m32, LOAD1, I_fdiv_m32, NOFL)
        KEEP1(fdiv_m64, LOAD1, I_fdiv_m64, NOFL)
        KEEP1(fidiv_m16, LOAD1, I_fidiv_m16, NOFL)
        KEEP1(fidiv_m32, LOAD1, I_fidiv_m32, NOFL)
        KEEP2(fdivr_st0i, I_fdivr_st0i, NOFL)
        KEEP2(fdivr_sti0, I_fdivr_sti0, NOFL)
        KEEP1(fdivrp, LOAD2, I_fdivrp, NOFL)
        KEEP1(fdivr_m32, LOAD1, I_fdivr_m32, NOFL)
        KEEP1(fdivr_m64, LOAD1, I_fdivr_m64, NOFL)
        KEEP1(fidivr_m16, LOAD1, I_fidivr_m16, NOFL)
        KEEP1(fidivr_m32, LOAD1, I_fidivr_m32, NOFL)
        KEEP1(fsqrt, LOAD1, I_fsqrt, NOFL)
        KEEP1(frndint, LOAD1, I_frndint, NOFL)
        KEEP1(ftst, LOAD1, I_ftst, NOFL)
        KEEP2(fcom_st1, I_fcom_st1, NOFL)
        KEEP1(fcomp_st1, LOAD2, I_fcomp_st1, NOFL)
        KEEP0(fcompp, LOAD2, I_fcompp)
        KEEP1(fcom_m32, LOAD1, I_fcom_m32, NOFL)
        KEEP1(fcom_m64, LOAD1, I_fcom_m64, NOFL)
        KEEP0(fcomp_m32, LOAD1, I_fcomp_m32)
        KEEP0(fcomp_m64, LOAD1, I_fcomp_m64)
        KEEP2(fucom_st1, I_fucom_st1, NOFL)
        KEEP1(fucomp_st1, LOAD2, I_fucomp_st1, NOFL)
        KEEP0(fucompp, LOAD2, I_fucompp)
/* fcomi, fcomip, fucomi, fucomip: C3 and C0 preset (C3 C2 C0 must stay
 * 1 0 1), C1 clear as fninit leaves it.  These instructions leave C1
 * unchanged on the AMD and Intel machines observed, where the SDM says they
 * clear it (docs/SPEC.md), so the regular stubs do not preset
 * it, and the `_c1` stubs, which do, check that it stays 1. */
#undef PRESETBITS
#define PRESETBITS 0x4100
        KEEP2(fcomi, I_fcomi, RFLAGS)
        KEEP1(fcomip, LOAD2, I_fcomip, RFLAGS)
        KEEP2(fucomi, I_fucomi, RFLAGS)
        KEEP1(fucomip, LOAD2, I_fucomip, RFLAGS)
#undef PRESETBITS
#define PRESETBITS 0x4300
        KEEP2(fcomi_c1, I_fcomi, RFLAGS)
        KEEP1(fcomip_c1, LOAD2, I_fcomip, RFLAGS)
        KEEP2(fucomi_c1, I_fucomi, RFLAGS)
        KEEP1(fucomip_c1, LOAD2, I_fucomip, RFLAGS)

/* Consumer sequences (docs/SPEC.md §26), as GCC 11 and Clang 15 emit
 * them at -O2 for x86-64 (the instruction bytes as the compilers'
 * objects have them).  The status word is read after the last x87
 * instruction of the sequence; C1 is preset as above.  Each sequence's
 * integer or m80fp result is at out+0. */

/* uint64 -> long double (GCC and Clang): fild m64int, then, when the top
 * bit is set, fadd m32fp of 2^64 (0x5F800000). */
        HEAD(x87_seq_u64told)
        PRESET
        fildll  (%rdi)
        movq    (%rdi), %rax
        testq   %rax, %rax
        jns     1f
        MEM(0xD8, 0)            /* FADD m32fp: D8 /0, of in+16 */
1:      fnstsw  (%rcx)
        fstpt   (%rsi)
        STOREFLAGS
        TAIL(x87_seq_u64told)
        HEAD(x87_seq_u64told_late)
        PRESET
        fildll  (%rdi)
        movq    (%rdi), %rax
        testq   %rax, %rax
        jns     1f
        MEM(0xD8, 0)
1:      fstpt   (%rsi)
        fnstsw  (%rcx)
        TAIL(x87_seq_u64told_late)

/* long double -> uint64 (GCC, with fisttp): ST(1) = 2^63 (fld m32fp of
 * 0x5F000000 from in+16), ST(0) = x; fcomi; if x >= 2^63 (CF = 0),
 * x - 2^63 by fsubrp ST(1), ST(0), fisttp m64int, and the top bit flipped;
 * otherwise fstp ST(1) and fisttp m64int. */
        HEAD(x87_seq_ldtou64)
        flds    16(%rdi)
        fldt    (%rdi)
        PRESET
        .byte   0xDB, 0xF1      /* FCOMI ST(0), ST(1) */
        jnb     2f
        .byte   0xDD, 0xD9      /* FSTP ST(1): DD D8+i */
        fisttpll (%rsi)
        fnstsw  (%rcx)
        jmp     3f
2:      .byte   0xDE, 0xE1      /* FSUBRP ST(1), ST(0): DE E0+i */
        fisttpll (%rsi)
        fnstsw  (%rcx)
        btcq    $63, (%rsi)
3:      TAIL(x87_seq_ldtou64)
        HEAD(x87_seq_ldtou64_late)
        flds    16(%rdi)
        fldt    (%rdi)
        PRESET
        .byte   0xDB, 0xF1
        jnb     2f
        .byte   0xDD, 0xD9
        fisttpll (%rsi)
        fnstsw  (%rcx)
        jmp     3f
2:      .byte   0xDE, 0xE1
        fisttpll (%rsi)
        fnstsw  (%rcx)
        btcq    $63, (%rsi)
3:      TAIL(x87_seq_ldtou64_late)

/* long double -> uint64 (Clang, without fisttp): ST(1) = x, ST(0) = 2^63;
 * fucomi; s = 2^63 if 2^63 <= x or unordered (setbe, fcmovbe), else +0
 * (fldz); x - s by fsubp ST(1), ST(0); truncation by RC = toward zero and
 * fistp m64int (fnstcw, or 0x0C00, fldcw, fistp, fldcw); the top bit
 * xored with the setbe bit. */
#define LDTOU64C(name, late)            \
        HEAD(name);                     \
        fldt    (%rdi);                 \
        flds    16(%rdi);               \
        PRESET;                         \
        xorl    %eax, %eax;             \
        .byte   0xDB, 0xE9;             \
        setbe   %al;                    \
        fldz;                           \
        .byte   0xDA, 0xD1;             \
        .byte   0xDD, 0xD9;             \
        .byte   0xDE, 0xE9;             \
        fnstcw  60(%rsp);               \
        movzwl  60(%rsp), %r8d;         \
        orl     $0x0C00, %r8d;          \
        movw    %r8w, 62(%rsp);         \
        fldcw   62(%rsp);               \
        fistpll (%rsi);                 \
        fldcw   60(%rsp);               \
        fnstsw  (%rcx);                 \
        shlq    $63, %rax;              \
        xorq    %rax, (%rsi);           \
        TAIL(name)
        /* FUCOMI ST(0), ST(1): DB E8+i; FCMOVBE ST(0), ST(1): DA D0+i;
         * FSTP ST(1): DD D8+i; FSUBP ST(1), ST(0): DE E8+i */
        LDTOU64C(x87_seq_ldtou64c, 0)
        LDTOU64C(x87_seq_ldtou64c_late, 1)

/* Truncation without fisttp (Clang's long double -> int64, and the same at
 * 16 and 32 bits): fnstcw, or RC = 11, fldcw, fistp, fldcw (restore). */
#define TRUNC(name, st)                 \
        HEAD(name);                     \
        fldt    (%rdi);                 \
        PRESET;                         \
        fnstcw  60(%rsp);               \
        movzwl  60(%rsp), %r8d;         \
        orl     $0x0C00, %r8d;          \
        movw    %r8w, 62(%rsp);         \
        fldcw   62(%rsp);               \
        st      (%rsi);                 \
        fldcw   60(%rsp);               \
        fnstsw  (%rcx);                 \
        TAIL(name)
        TRUNC(x87_seq_trunc16, fistps)
        TRUNC(x87_seq_trunc16_late, fistps)
        TRUNC(x87_seq_trunc32, fistpl)
        TRUNC(x87_seq_trunc32_late, fistpl)
        TRUNC(x87_seq_trunc64, fistpll)
        TRUNC(x87_seq_trunc64_late, fistpll)

/* Fault injection (`--fault pop`): each popping form replaced by the
 * instruction that leaves the same value in ST(0) and pops once fewer
 * (faddp by fadd ST(0), ST(1); fsubp, ST(1) - ST(0), by fsubr ST(0), ST(1);
 * fcompp by fcomp; fcomp by fcom; fcomip by fcomi), with the stores of the
 * popping form.  One register is left on the stack, which only TOP and the
 * tag word show. */
#define POP1(name, insn, fl)      \
        HEAD(x87_##name##_pop);   \
        LOAD2; PRESET;            \
        insn;                     \
        fnstsw  (%rcx);           \
        fl;                       \
        fstpt   (%rsi);           \
        STOREFLAGS;               \
        TAIL(x87_##name##_pop)
#define POP0(name, ld, insn)      \
        HEAD(x87_##name##_pop);   \
        ld; PRESET;               \
        insn;                     \
        fnstsw  (%rcx);           \
        TAIL(x87_##name##_pop)
        POP1(faddp, I_fadd_st0i, NOFL)
        POP1(fmulp, I_fmul_st0i, NOFL)
        POP1(fsubp, I_fsubr_st0i, NOFL)
        POP1(fsubrp, I_fsub_st0i, NOFL)
        POP1(fdivp, I_fdivr_st0i, NOFL)
        POP1(fdivrp, I_fdiv_st0i, NOFL)
        POP1(fcomp_st1, I_fcom_st1, NOFL)
        POP1(fucomp_st1, I_fucom_st1, NOFL)
        POP0(fcompp, LOAD2, I_fcomp_st1)
        POP0(fucompp, LOAD2, I_fucomp_st1)
        POP0(fcomp_m32, LOAD1, I_fcom_m32)
        POP0(fcomp_m64, LOAD1, I_fcom_m64)
#undef PRESETBITS
#define PRESETBITS 0x4100
        POP1(fcomip, I_fcomi, RFLAGS)
        POP1(fucomip, I_fucomi, RFLAGS)
#undef PRESETBITS
#define PRESETBITS 0x4300
        POP1(fcomip_c1, I_fcomi, RFLAGS)
        POP1(fucomip_c1, I_fucomi, RFLAGS)

/* fscale, fxtract, fprem, fprem1 (docs/SPEC.md §31).  Each leaves two
 * registers: the result in ST(0) and ST(1) unchanged (fscale, fprem,
 * fprem1; ST(0) = a, ST(1) = b), or the significand in ST(0) and the
 * exponent in ST(1) (fxtract, one operand loaded).  The stubs set all
 * four condition codes C3 C2 C1 C0 to 1, and the `_p0` stubs to 0, after
 * the loads (PRESET4 clears the four, then sets PRESETBITS, since the
 * loads leave C0 C2 C3 undefined): a code that reads as the preset in both
 * is left unchanged, one that follows the operands is written.
 * The `_late` stubs (fault injection) read the status word after an
 * `fld st(0); fstp m80fp` pair, which clears C1 and leaves TOP as the
 * instruction left it, so that only the condition-code check can see the
 * late reading. */
#define PRESET4                   \
        fnstenv 16(%rsp);         \
        andw    $0xB8FF, 20(%rsp); \
        orw     $PRESETBITS, 20(%rsp); \
        fldenv  16(%rsp)
#define I_fscale .byte 0xD9, 0xFD /* FSCALE: D9 FD */
#define I_fxtract .byte 0xD9, 0xF4 /* FXTRACT: D9 F4 */
#define I_fprem .byte 0xD9, 0xF8 /* FPREM: D9 F8 */
#define I_fprem1 .byte 0xD9, 0xF5 /* FPREM1: D9 F5 */
#define KEEP2L(name, ld, insn)    \
        HEAD(x87_##name);         \
        ld; PRESET4;              \
        insn;                     \
        fnstsw  (%rcx);           \
        fstpt   (%rsi);           \
        STOREFLAGS;               \
        fstpt   16(%rsi);         \
        STOREFLAGS;               \
        TAIL(x87_##name);         \
        HEAD(x87_##name##_late);  \
        ld; PRESET4;              \
        insn;                     \
        fld     %st(0);           \
        fstpt   (%rsi);           \
        fnstsw  (%rcx);           \
        fstpt   (%rsi);           \
        fstpt   16(%rsi);         \
        TAIL(x87_##name##_late)
#undef PRESETBITS
#define PRESETBITS 0x4700
        KEEP2L(fscale, LOAD2, I_fscale)
        KEEP2L(fxtract, LOAD1, I_fxtract)
        KEEP2L(fprem, LOAD2, I_fprem)
        KEEP2L(fprem1, LOAD2, I_fprem1)
#undef PRESETBITS
#define PRESETBITS 0x0000
        KEEP2L(fscale_p0, LOAD2, I_fscale)
        KEEP2L(fxtract_p0, LOAD1, I_fxtract)
        KEEP2L(fprem_p0, LOAD2, I_fprem)
        KEEP2L(fprem1_p0, LOAD2, I_fprem1)
#undef PRESETBITS
#define PRESETBITS 0x4300

        .section .note.GNU-stack,"",@progbits
