/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE. */

/* x87 observation stubs for milestone 20d (PLAN.md, x87 extended: the
 * control word, unmasked exceptions; Testing 11): one instruction under an
 * arbitrary control word, any precision control, any rounding control and
 * any subset of the six exception masks clear.  Driven by obs.c.
 *
 * Signature of every stub (System V):
 *   void obs_<name>(const void *in, void *out, uint32_t cw, uint16_t *sw);
 *                   rdi=in          rsi=out    edx=cw       rcx=sw
 *
 * `in`: a (m80fp) at in+0; b at in+16, m80fp for the register forms, or the
 * memory operand of the form under test (m16int, m32int, m64int, m32fp,
 * m64fp, m80fp); the register sentinel (m80fp) at in+32.
 * `out` (64-byte aligned): the memory destination at out+0 (the caller
 * prefills it with a sentinel), RFLAGS at out+16, the fxsave image at
 * out+32 (512 bytes).
 *
 * Each stub saves the caller's control word and MXCSR, runs `fninit`, and
 * fills all eight physical registers with the sentinel (eight `fld m80fp`,
 * then `ffree` of each: TOP is 0 again, every tag empty, every register
 * holds the sentinel).  It loads `cw`, loads its register operands (b then
 * a, or a), presets C3, C1 and C0 to 1 (fnstenv, OR, fldenv), executes the
 * instruction under test (opcode bytes from the SDM's opcode column, Vol. 2;
 * the comment gives the Intel form), and then, before any waiting
 * instruction:
 *   fnstsw  -> *sw            (the status word at once after the insn)
 *   pushfq  -> out+16         (for fcomi/fucomi)
 *   fxsave  -> out+32         (the registers and status word)
 * fnstsw and fxsave do not wait.  Then `fwait`: an unmasked exception left
 * pending by the instruction is delivered here as SIGFPE, and obs.c's
 * handler records the x87 state of the signal context and leaves with
 * siglongjmp.  Without a fault the stub runs `fninit`, restores the
 * caller's control word and MXCSR, and returns; after a fault obs.c does
 * the same.
 *
 * Physical registers: with two register operands R7 = b = ST(1) and
 * R6 = a = ST(0) (TOP = 6 before the instruction); with one, R7 = a
 * (TOP = 7); with none (the loads), the pushed register is R7.  A
 * destination the instruction did not write still holds its operand, or,
 * for a push, the sentinel.
 */
        .text

/* Memory source [rdi + 16]: mod = 01, rm = 111, disp8 = 0x10. */
#define MEM(op, r)  .byte op, 0x47 + 8 * (r), 0x10
/* Memory destination [rsi]: mod = 00, rm = 110. */
#define MDST(op, r) .byte op, 0x06 + 8 * (r)

#define PRELOAD                                   \
        fldt 32(%rdi); fldt 32(%rdi); fldt 32(%rdi); fldt 32(%rdi); \
        fldt 32(%rdi); fldt 32(%rdi); fldt 32(%rdi); fldt 32(%rdi); \
        .byte 0xDD, 0xC0, 0xDD, 0xC1, 0xDD, 0xC2, 0xDD, 0xC3;      \
        .byte 0xDD, 0xC4, 0xDD, 0xC5, 0xDD, 0xC6, 0xDD, 0xC7
        /* FFREE ST(i): DD C0+i */

#define L0
#define L1 fldt (%rdi)
#define L2 fldt 16(%rdi); fldt (%rdi)

#define OBS(name, ld, ...)                        \
        .globl obs_##name;                        \
        .type obs_##name,@function;               \
obs_##name:                                       \
        subq    $72, %rsp;                        \
        fnstcw  0(%rsp);                          \
        stmxcsr 4(%rsp);                          \
        fninit;                                   \
        PRELOAD;                                  \
        movw    %dx, 8(%rsp);                     \
        fldcw   8(%rsp);                          \
        ld;                                       \
        fnstenv 16(%rsp);                         \
        orw     $0x4300, 20(%rsp);                \
        fldenv  16(%rsp);                         \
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
        .size obs_##name, .-obs_##name

/* Arithmetic: register forms (i = 1), m32fp, m64fp, m16int, m32int. */
#define ARITH(n, st0i, sti0, r)                  \
        OBS(n##_st0i, L2, .byte 0xD8, st0i);      \
        OBS(n##_sti0, L2, .byte 0xDC, sti0);      \
        OBS(n##p, L2, .byte 0xDE, sti0);          \
        OBS(n##_m32, L1, MEM(0xD8, r));           \
        OBS(n##_m64, L1, MEM(0xDC, r));           \
        OBS(n##_mi16, L1, MEM(0xDE, r));          \
        OBS(n##_mi32, L1, MEM(0xDA, r))
        /* FADD ST(0),ST(i): D8 C0+i; FADD ST(i),ST(0): DC C0+i;
         * FADDP ST(i),ST(0): DE C0+i; FADD m32fp D8 /0; m64fp DC /0;
         * FIADD m16int DE /0; m32int DA /0 (and likewise below) */
        ARITH(fadd, 0xC1, 0xC1, 0)
        ARITH(fmul, 0xC9, 0xC9, 1)
        /* FSUB ST(0),ST(i) D8 E0+i; FSUB ST(i),ST(0) DC E8+i;
         * FSUBP DE E8+i; FSUB m D8/DC/DE/DA /4 */
        ARITH(fsub, 0xE1, 0xE9, 4)
        /* FSUBR ST(0),ST(i) D8 E8+i; FSUBR ST(i),ST(0) DC E0+i;
         * FSUBRP DE E0+i; FSUBR m /5 */
        ARITH(fsubr, 0xE9, 0xE1, 5)
        /* FDIV ST(0),ST(i) D8 F0+i; FDIV ST(i),ST(0) DC F8+i;
         * FDIVP DE F8+i; FDIV m /6 */
        ARITH(fdiv, 0xF1, 0xF9, 6)
        /* FDIVR ST(0),ST(i) D8 F8+i; FDIVR ST(i),ST(0) DC F0+i;
         * FDIVRP DE F0+i; FDIVR m /7 */
        ARITH(fdivr, 0xF9, 0xF1, 7)

        OBS(fsqrt, L1, .byte 0xD9, 0xFA)          /* FSQRT: D9 FA */
        OBS(fchs, L1, .byte 0xD9, 0xE0)           /* FCHS: D9 E0 */
        OBS(fabs, L1, .byte 0xD9, 0xE1)           /* FABS: D9 E1 */
        OBS(fxam, L1, .byte 0xD9, 0xE5)           /* FXAM: D9 E5 */
        OBS(ftst, L1, .byte 0xD9, 0xE4)           /* FTST: D9 E4 */
        OBS(frndint, L1, .byte 0xD9, 0xFC)        /* FRNDINT: D9 FC */

        /* Comparisons */
        OBS(fcom_st1, L2, .byte 0xD8, 0xD1)       /* FCOM ST(1): D8 D0+i */
        OBS(fcomp_st1, L2, .byte 0xD8, 0xD9)      /* FCOMP ST(1): D8 D8+i */
        OBS(fcompp, L2, .byte 0xDE, 0xD9)         /* FCOMPP: DE D9 */
        OBS(fucom_st1, L2, .byte 0xDD, 0xE1)      /* FUCOM ST(1): DD E0+i */
        OBS(fucompp, L2, .byte 0xDA, 0xE9)        /* FUCOMPP: DA E9 */
        OBS(fcom_m32, L1, MEM(0xD8, 2))           /* FCOM m32fp: D8 /2 */
        OBS(fcom_m64, L1, MEM(0xDC, 2))           /* FCOM m64fp: DC /2 */
        OBS(fcomi, L2, .byte 0xDB, 0xF1)          /* FCOMI ST(0),ST(i): DB F0+i */
        OBS(fcomip, L2, .byte 0xDF, 0xF1)         /* FCOMIP: DF F0+i */
        OBS(fucomi, L2, .byte 0xDB, 0xE9)         /* FUCOMI ST(0),ST(i): DB E8+i */
        OBS(fucomip, L2, .byte 0xDF, 0xE9)        /* FUCOMIP: DF E8+i */

        /* Loads, pushing R7 */
        OBS(fld32, L0, MEM(0xD9, 0))              /* FLD m32fp: D9 /0 */
        OBS(fld64, L0, MEM(0xDD, 0))              /* FLD m64fp: DD /0 */
        OBS(fld80, L0, MEM(0xDB, 5))              /* FLD m80fp: DB /5 */
        OBS(fild16, L0, MEM(0xDF, 0))             /* FILD m16int: DF /0 */
        OBS(fild32, L0, MEM(0xDB, 0))             /* FILD m32int: DB /0 */
        OBS(fild64, L0, MEM(0xDF, 5))             /* FILD m64int: DF /5 */

        /* Stores of ST(0) = a to [rsi] */
        OBS(fst32, L1, MDST(0xD9, 2))             /* FST m32fp: D9 /2 */
        OBS(fstp32, L1, MDST(0xD9, 3))            /* FSTP m32fp: D9 /3 */
        OBS(fst64, L1, MDST(0xDD, 2))             /* FST m64fp: DD /2 */
        OBS(fstp64, L1, MDST(0xDD, 3))            /* FSTP m64fp: DD /3 */
        OBS(fstp80, L1, MDST(0xDB, 7))            /* FSTP m80fp: DB /7 */
        OBS(fist16, L1, MDST(0xDF, 2))            /* FIST m16int: DF /2 */
        OBS(fist32, L1, MDST(0xDB, 2))            /* FIST m32int: DB /2 */
        OBS(fistp16, L1, MDST(0xDF, 3))           /* FISTP m16int: DF /3 */
        OBS(fistp32, L1, MDST(0xDB, 3))           /* FISTP m32int: DB /3 */
        OBS(fistp64, L1, MDST(0xDF, 7))           /* FISTP m64int: DF /7 */
        OBS(fisttp16, L1, MDST(0xDF, 1))          /* FISTTP m16int: DF /1 */
        OBS(fisttp32, L1, MDST(0xDB, 1))          /* FISTTP m32int: DB /1 */
        OBS(fisttp64, L1, MDST(0xDD, 1))          /* FISTTP m64int: DD /1 */


/* Control-word sequences (the `cwseq` program, Env.fldcw): a register
 * operation under cws[0], then fldcw cws[1], then fldcw cws[2], with the
 * status word stored (fnstsw, which does not wait) after each step.
 *
 *   void obs_cwseq_<op>(const void *in, void *out, const uint16_t *cws,
 *                       uint16_t *sws);   rdi=in rsi=out rdx=cws rcx=sws
 *
 * in+0 = a = ST(0), in+16 = b = ST(1) (m80fp each).  sws[0] after the
 * operation, sws[1] after fldcw cws[1], sws[2] after fldcw cws[2]; the
 * fxsave image at out+32 before the final fwait.  The caller prefills sws
 * with 0xEEEE, so a step that did not run (a fault delivered at an fldcw)
 * is seen.  An fldcw that delivers a pending exception faults with the
 * opcode byte D9 at RIP; the final fwait with 9B. */
#define CWSEQ(name, ...)                          \
        .globl obs_cwseq_##name;                  \
        .type obs_cwseq_##name,@function;         \
obs_cwseq_##name:                                 \
        subq    $24, %rsp;                        \
        fnstcw  0(%rsp);                          \
        stmxcsr 4(%rsp);                          \
        fninit;                                   \
        fldcw   0(%rdx);                          \
        fldt    16(%rdi);                         \
        fldt    (%rdi);                           \
        __VA_ARGS__;                              \
        fnstsw  0(%rcx);                          \
        fldcw   2(%rdx);                          \
        fnstsw  2(%rcx);                          \
        fldcw   4(%rdx);                          \
        fnstsw  4(%rcx);                          \
        fxsave  32(%rsi);                         \
        fwait;                                    \
        fninit;                                   \
        fldcw   0(%rsp);                          \
        ldmxcsr 4(%rsp);                          \
        addq    $24, %rsp;                        \
        ret;                                      \
        .size obs_cwseq_##name, .-obs_cwseq_##name

        CWSEQ(fdiv, .byte 0xD8, 0xF1)             /* FDIV ST(0),ST(1) */
        CWSEQ(fmul, .byte 0xD8, 0xC9)             /* FMUL ST(0),ST(1) */

        .section .note.GNU-stack,"",@progbits
