/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/* Hand-written stubs executing exactly one x87 instruction each
 * (tests/ORACLES.md, x87 hardware).
 *
 * Signature of every stub (System V):
 *   void stub(const void *in, void *out, uint32_t cw, uint16_t *sw);
 *             rdi=in          rsi=out    edx=cw       rcx=sw
 *
 * `in` holds the operand in its memory format (m32fp, m64fp, m80fp, or a
 * 16, 32 or 64-bit integer), `out` receives the result in its memory
 * format (m80fp for the register results, which are stored with
 * `fstp m80fp`).
 *
 * Each stub saves the caller's x87 control word and MXCSR, runs `fninit`,
 * loads `cw` with `fldcw`, loads the operand (`fld m80fp`, or the memory
 * operand of the instruction under test), executes the instruction under
 * test (label `<stub>_insn`), and at once stores the status word with
 * `fnstsw` to *sw, before anything else touches the x87 state: `fstp m80fp`
 * clears C1.  Only then does it store the register result, or pop the
 * operand of a non-popping store, so the register stack is empty on
 * return; then it restores the caller's control word and MXCSR.  After the
 * `fstp m80fp` of a register result (the loads, `fchs`, `fabs`, `fxam`) it
 * reads the status word again and ORs that store's exception flags into
 * *sw (`STOREFLAGS`), so the store's own flags are checked too: `fld m80fp`
 * followed by `fstp m80fp` must raise nothing.
 *
 * The `_late` stubs are a deliberately broken variant for fault injection:
 * they store the status word after the result store (or the pop), so C1
 * is lost wherever the instruction set it.  A harness that checks C1 must
 * report them.
 */
        .text

#define PRO                       \
        subq    $24, %rsp;        \
        fnstcw  0(%rsp);          \
        stmxcsr 4(%rsp);          \
        fninit;                   \
        movw    %dx, 8(%rsp);     \
        fldcw   8(%rsp)

#define EPI                       \
        fldcw   0(%rsp);          \
        ldmxcsr 4(%rsp);          \
        addq    $24, %rsp;        \
        ret

#define HEAD(name)                \
        .globl name;              \
        .type name,@function;     \
name:   PRO;                      \
        .globl name##_insn

#define TAIL(name)                \
        EPI;                      \
        .size name, .-name

/* After the `fstp m80fp` of a register result: OR the exception, SF and
 * ES bits (0-7) of the status word as the store left them into *sw, so a
 * flag raised by the store itself is reported.  The flags are sticky, so
 * this adds exactly the store's; C1 and the other condition codes stay as
 * the instruction under test left them.  Uses %ax and 12(%rsp). */
#define STOREFLAGS                \
        fnstsw  12(%rsp);         \
        movw    12(%rsp), %ax;    \
        andw    $0x00FF, %ax;     \
        orw     %ax, (%rcx)

/* load from memory: the instruction under test is the load */
#define LOAD(name, insn)          \
        HEAD(x87_##name);         \
x87_##name##_insn:                \
        insn    (%rdi);           \
        fnstsw  (%rcx);           \
        fstpt   (%rsi);           \
        STOREFLAGS;               \
        TAIL(x87_##name);         \
        HEAD(x87_##name##_late);  \
x87_##name##_late_insn:           \
        insn    (%rdi);           \
        fstpt   (%rsi);           \
        fnstsw  (%rcx);           \
        TAIL(x87_##name##_late)

/* on ST(0), loaded with fld m80fp */
#define UNARY(name, insn)         \
        HEAD(x87_##name);         \
        fldt    (%rdi);           \
x87_##name##_insn:                \
        insn;                     \
        fnstsw  (%rcx);           \
        fstpt   (%rsi);           \
        STOREFLAGS;               \
        TAIL(x87_##name);         \
        HEAD(x87_##name##_late);  \
        fldt    (%rdi);           \
x87_##name##_late_insn:           \
        insn;                     \
        fstpt   (%rsi);           \
        fnstsw  (%rcx);           \
        TAIL(x87_##name##_late)

/* non-popping store of ST(0) to memory; the operand is popped afterwards */
#define STORE(name, insn)         \
        HEAD(x87_##name);         \
        fldt    (%rdi);           \
x87_##name##_insn:                \
        insn    (%rsi);           \
        fnstsw  (%rcx);           \
        fstp    %st(0);           \
        TAIL(x87_##name);         \
        HEAD(x87_##name##_late);  \
        fldt    (%rdi);           \
x87_##name##_late_insn:           \
        insn    (%rsi);           \
        fstp    %st(0);           \
        fnstsw  (%rcx);           \
        TAIL(x87_##name##_late)

/* popping store of ST(0) to memory: the store is the last x87 operation,
 * so the late variant is the same instruction sequence */
#define STOREP(name, insn)        \
        HEAD(x87_##name);         \
        fldt    (%rdi);           \
x87_##name##_insn:                \
        insn    (%rsi);           \
        fnstsw  (%rcx);           \
        TAIL(x87_##name);         \
        HEAD(x87_##name##_late);  \
        fldt    (%rdi);           \
x87_##name##_late_insn:           \
        insn    (%rsi);           \
        fnstsw  (%rcx);           \
        TAIL(x87_##name##_late)

        /* fld m32fp, m64fp, m80fp */
        LOAD(fld32, flds)
        LOAD(fld64, fldl)
        LOAD(fld80, fldt)
        /* fild m16int, m32int, m64int */
        LOAD(fild16, filds)
        LOAD(fild32, fildl)
        LOAD(fild64, fildll)
        /* fst/fstp m32fp, m64fp */
        STORE(fst32, fsts)
        STOREP(fstp32, fstps)
        STORE(fst64, fstl)
        STOREP(fstp64, fstpl)
        /* fist m16int, m32int (no 64-bit form); fistp m16int, m32int, m64int */
        STORE(fist16, fists)
        STORE(fist32, fistl)
        STOREP(fistp16, fistps)
        STOREP(fistp32, fistpl)
        STOREP(fistp64, fistpll)
        /* fisttp m16int, m32int, m64int */
        STOREP(fisttp16, fisttps)
        STOREP(fisttp32, fisttpl)
        STOREP(fisttp64, fisttpll)
        /* fchs, fabs, fxam on ST(0) */
        UNARY(fchs, fchs)
        UNARY(fabs, fabs)
        UNARY(fxam, fxam)

        .section .note.GNU-stack,"",@progbits
