/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE. */

/* x87 stubs for the control-word differential tests (each precision
 * control and each mask unmasked): one instruction under an
 * arbitrary control word and a preset status word.  Driven by driver.c
 * (the `bin3` and `exec` commands); the method is that of obs.S.
 *
 * Signature of every stub (System V):
 *   void x87x_<name>(const void *in, void *out, uint32_t cw, uint16_t *sw);
 *                    rdi=in          rsi=out    edx=cw       rcx=sw
 *
 * `in`: a (m80fp) at in+0; b at in+16, m80fp for the register forms, or
 * the memory operand of the form under test (m16int, m32int, m64int,
 * m32fp, m64fp, m80fp); the preset status word (uint16, TOP bits zero) at in+32.
 * `out` (64-byte aligned): the memory destination at out+0 (the caller
 * prefills it with a sentinel), RFLAGS at out+16, the fxsave image at
 * out+32 (512 bytes).
 *
 * Each stub saves the caller's control word and MXCSR, runs `fninit`,
 * fills all eight physical registers with the sentinel x87x_sent (eight
 * `fld m80fp`, then `ffree` of each: TOP is 0 again, every tag empty), loads
 * `cw` with `fldcw`, loads its register operands (b then a, or a), and
 * writes the preset into the status word (fnstenv; the stored status word's
 * TOP kept, every other bit replaced by the preset; fldenv).  Then
 * `xor %eax, %eax` leaves ZF PF CF = 1 1 0, which no comparison writes, so
 * an unwritten RFLAGS update of fcomi/fucomi is seen.  Then the instruction
 * under test (opcode bytes from the SDM's opcode column, Vol. 2; the
 * comment gives the Intel form), and before any waiting instruction:
 *   fnstsw  -> *sw            (the status word at once after the insn)
 *   pushfq  -> out+16         (for fcomi/fucomi)
 *   fxsave  -> out+32         (the registers, tag and status word)
 * Then `fwait`: an unmasked exception left pending by the instruction is
 * delivered there as SIGFPE.  driver.c's handler copies the x87 state of
 * the signal context and resumes after the fwait (one byte, 0x9B), where
 * the stub's non-waiting `fninit` discards the pending exception, and the
 * caller's control word and MXCSR are restored.
 *
 * Physical registers: with two register operands R7 = b = ST(1) and
 * R6 = a = ST(0) (TOP = 6 before the instruction); with one, R7 = a
 * (TOP = 7); with none (the loads), the pushed register is R7.  A
 * destination the instruction did not write still holds its operand, or,
 * for a push, the sentinel.
 */
        .section .rodata
        .p2align 4
        .globl x87x_sent
x87x_sent:
        .byte 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xff, 0x7f
        .text

/* Memory source [rdi + 16]: mod = 01, rm = 111, disp8 = 0x10. */
#define MEM(op, r)  .byte op, 0x47 + 8 * (r), 0x10
/* Memory destination [rsi]: mod = 00, rm = 110. */
#define MDST(op, r) .byte op, 0x06 + 8 * (r)

#define S fldt x87x_sent(%rip)
#define PRELOAD                                   \
        S; S; S; S; S; S; S; S;                   \
        .byte 0xDD, 0xC0, 0xDD, 0xC1, 0xDD, 0xC2, 0xDD, 0xC3;      \
        .byte 0xDD, 0xC4, 0xDD, 0xC5, 0xDD, 0xC6, 0xDD, 0xC7
        /* FFREE ST(i): DD C0+i */

#define L0
#define L1 fldt (%rdi)
#define L2 fldt 16(%rdi); fldt (%rdi)

#define EX(name, ld, ...)                         \
        .globl x87x_##name;                       \
        .type x87x_##name,@function;              \
x87x_##name:                                      \
        subq    $72, %rsp;                        \
        fnstcw  0(%rsp);                          \
        stmxcsr 4(%rsp);                          \
        fninit;                                   \
        PRELOAD;                                  \
        movw    %dx, 8(%rsp);                     \
        fldcw   8(%rsp);                          \
        ld;                                       \
        fnstenv 16(%rsp);                         \
        movw    20(%rsp), %ax;                    \
        andw    $0x3800, %ax;                     \
        orw     32(%rdi), %ax;                    \
        movw    %ax, 20(%rsp);                    \
        fldenv  16(%rsp);                         \
        xorl    %eax, %eax;                       \
        __VA_ARGS__;                              \
        fnstsw  (%rcx);                           \
        pushfq;                                   \
        popq    %rax;                             \
        movq    %rax, 16(%rsi);                   \
        fxsave  32(%rsi);                         \
        fwait;                                    \
        fninit;                                   \
        fldcw   0(%rsp);                          \
        ldmxcsr 4(%rsp);                          \
        addq    $72, %rsp;                        \
        ret;                                      \
        .size x87x_##name, .-x87x_##name

/* Arithmetic: register forms (i = 1), m32fp, m64fp, m16int, m32int. */
#define ARITH(n, st0i, sti0, r)                   \
        EX(f##n##_st0i, L2, .byte 0xD8, st0i);    \
        EX(f##n##_sti0, L2, .byte 0xDC, sti0);    \
        EX(f##n##p, L2, .byte 0xDE, sti0);        \
        EX(f##n##_m32, L1, MEM(0xD8, r));         \
        EX(f##n##_m64, L1, MEM(0xDC, r));         \
        EX(fi##n##_m16, L1, MEM(0xDE, r));        \
        EX(fi##n##_m32, L1, MEM(0xDA, r))
        /* FADD ST(0),ST(i): D8 C0+i; FADD ST(i),ST(0): DC C0+i;
         * FADDP ST(i),ST(0): DE C0+i; FADD m32fp D8 /0; m64fp DC /0;
         * FIADD m16int DE /0; m32int DA /0 (and likewise below) */
        ARITH(add, 0xC1, 0xC1, 0)
        /* FMUL ST(0),ST(i) D8 C8+i; FMUL ST(i),ST(0) DC C8+i; FMULP DE C8+i; /1 */
        ARITH(mul, 0xC9, 0xC9, 1)
        /* FSUB ST(0),ST(i) D8 E0+i; FSUB ST(i),ST(0) DC E8+i;
         * FSUBP DE E8+i; FSUB m D8/DC/DE/DA /4 */
        ARITH(sub, 0xE1, 0xE9, 4)
        /* FSUBR ST(0),ST(i) D8 E8+i; FSUBR ST(i),ST(0) DC E0+i;
         * FSUBRP DE E0+i; FSUBR m /5 */
        ARITH(subr, 0xE9, 0xE1, 5)
        /* FDIV ST(0),ST(i) D8 F0+i; FDIV ST(i),ST(0) DC F8+i;
         * FDIVP DE F8+i; FDIV m /6 */
        ARITH(div, 0xF1, 0xF9, 6)
        /* FDIVR ST(0),ST(i) D8 F8+i; FDIVR ST(i),ST(0) DC F0+i;
         * FDIVRP DE F0+i; FDIVR m /7 */
        ARITH(divr, 0xF9, 0xF1, 7)

        EX(fsqrt, L1, .byte 0xD9, 0xFA)           /* FSQRT: D9 FA */
        EX(fchs, L1, .byte 0xD9, 0xE0)            /* FCHS: D9 E0 */
        EX(frndint, L1, .byte 0xD9, 0xFC)         /* FRNDINT: D9 FC */
        EX(fabs, L1, .byte 0xD9, 0xE1)            /* FABS: D9 E1 */
        EX(fxam, L1, .byte 0xD9, 0xE5)            /* FXAM: D9 E5 */
        EX(ftst, L1, .byte 0xD9, 0xE4)            /* FTST: D9 E4 */

        /* Comparisons */
        EX(fcom_st1, L2, .byte 0xD8, 0xD1)        /* FCOM ST(1): D8 D0+i */
        EX(fcomp_st1, L2, .byte 0xD8, 0xD9)       /* FCOMP ST(1): D8 D8+i */
        EX(fcompp, L2, .byte 0xDE, 0xD9)          /* FCOMPP: DE D9 */
        EX(fcom_m32, L1, MEM(0xD8, 2))            /* FCOM m32fp: D8 /2 */
        EX(fcom_m64, L1, MEM(0xDC, 2))            /* FCOM m64fp: DC /2 */
        EX(fcomp_m32, L1, MEM(0xD8, 3))           /* FCOMP m32fp: D8 /3 */
        EX(fcomp_m64, L1, MEM(0xDC, 3))           /* FCOMP m64fp: DC /3 */
        EX(fucom_st1, L2, .byte 0xDD, 0xE1)       /* FUCOM ST(1): DD E0+i */
        EX(fucomp_st1, L2, .byte 0xDD, 0xE9)      /* FUCOMP ST(1): DD E8+i */
        EX(fucompp, L2, .byte 0xDA, 0xE9)         /* FUCOMPP: DA E9 */
        EX(fcomi, L2, .byte 0xDB, 0xF1)           /* FCOMI ST(0),ST(i): DB F0+i */
        EX(fcomip, L2, .byte 0xDF, 0xF1)          /* FCOMIP: DF F0+i */
        EX(fucomi, L2, .byte 0xDB, 0xE9)          /* FUCOMI ST(0),ST(i): DB E8+i */
        EX(fucomip, L2, .byte 0xDF, 0xE9)         /* FUCOMIP: DF E8+i */

        /* Loads of the operand at in+16, pushing R7 */
        EX(fld32, L0, MEM(0xD9, 0))               /* FLD m32fp: D9 /0 */
        EX(fld64, L0, MEM(0xDD, 0))               /* FLD m64fp: DD /0 */
        EX(fild16, L0, MEM(0xDF, 0))              /* FILD m16int: DF /0 */
        EX(fild32, L0, MEM(0xDB, 0))              /* FILD m32int: DB /0 */
        EX(fild64, L0, MEM(0xDF, 5))              /* FILD m64int: DF /5 */
        EX(fld80, L0, MEM(0xDB, 5))               /* FLD m80fp: DB /5 */

        /* Stores of ST(0) = a to [rsi] */
        EX(fst32, L1, MDST(0xD9, 2))              /* FST m32fp: D9 /2 */
        EX(fstp32, L1, MDST(0xD9, 3))             /* FSTP m32fp: D9 /3 */
        EX(fst64, L1, MDST(0xDD, 2))              /* FST m64fp: DD /2 */
        EX(fstp64, L1, MDST(0xDD, 3))             /* FSTP m64fp: DD /3 */
        EX(fstp80, L1, MDST(0xDB, 7))             /* FSTP m80fp: DB /7 */
        EX(fist16, L1, MDST(0xDF, 2))             /* FIST m16int: DF /2 */
        EX(fist32, L1, MDST(0xDB, 2))             /* FIST m32int: DB /2 */
        EX(fistp16, L1, MDST(0xDF, 3))            /* FISTP m16int: DF /3 */
        EX(fistp32, L1, MDST(0xDB, 3))            /* FISTP m32int: DB /3 */
        EX(fistp64, L1, MDST(0xDF, 7))            /* FISTP m64int: DF /7 */
        EX(fisttp16, L1, MDST(0xDF, 1))           /* FISTTP m16int: DF /1 */
        EX(fisttp32, L1, MDST(0xDB, 1))           /* FISTTP m32int: DB /1 */
        EX(fisttp64, L1, MDST(0xDD, 1))           /* FISTTP m64int: DD /1 */

        .section .note.GNU-stack,"",@progbits
