/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/* Hand-written stubs executing exactly one SSE/FMA3 instruction each.
 *
 * Signature of every stub (System V):
 *   uint64_t stub(uint64_t a, uint64_t b, uint64_t c,
 *                 uint32_t mxcsr_in, uint32_t *mxcsr_out);
 *            rdi=a  rsi=b  rdx=c  ecx=mxcsr_in  r8=mxcsr_out
 *
 * Register conventions (the instruction under test always sees exactly
 * these registers, so the C compiler cannot reorder operands):
 *   binary  : xmm0 = a (first source and destination), xmm1 = b (second
 *             source).  `op %xmm1, %xmm0` in AT&T syntax.  Result = xmm0.
 *   unary   : xmm0 = b (prior destination contents), xmm1 = a (source).
 *             Result = xmm0 (low 32 or 64 bits).
 *   compare : xmm0 = a, xmm1 = b; result = RFLAGS & 0x8D5 (OF SF ZF AF PF CF).
 *   cvtsi2s*: xmm0 = b (prior destination), integer source = a.
 *   cvtts*2si: xmm0 = a; result = eax (zero-extended) or rax, which is
 *             preloaded with b.
 *   fma     : xmm0 = a, xmm1 = b, xmm2 = c (Intel operand 1, 2, 3).
 *
 * MXCSR handling: the caller's MXCSR is saved, mxcsr_in is loaded
 * immediately before the instruction, MXCSR is stored to *mxcsr_out
 * immediately after it, and the caller's MXCSR is restored.
 * The label `<stub>_insn` marks the instruction under test.
 */
        .text

#define PROLOGUE                  \
        subq    $24, %rsp;        \
        stmxcsr 8(%rsp);          \
        movl    %ecx, 0(%rsp);    \
        movq    %rdi, %xmm0;      \
        movq    %rsi, %xmm1;      \
        movq    %rdx, %xmm2;      \
        ldmxcsr 0(%rsp)

#define EPILOGUE                  \
        stmxcsr 0(%r8);           \
        ldmxcsr 8(%rsp);          \
        addq    $24, %rsp;        \
        ret

/* binary: xmm0 = xmm0 op xmm1 */
#define BIN(name, insn)           \
        .globl name;              \
        .type name,@function;     \
name:   PROLOGUE;                 \
        .globl name##_insn;       \
name##_insn:                      \
        insn    %xmm1, %xmm0;     \
        movq    %xmm0, %rax;      \
        EPILOGUE;                 \
        .size name, .-name

/* unary: xmm0 <- op(xmm1); xmm0 preloaded with b */
#define UN(name, insn)            \
        .globl name;              \
        .type name,@function;     \
name:   PROLOGUE;                 \
        movq    %rdi, %xmm1;      \
        movq    %rsi, %xmm0;      \
        .globl name##_insn;       \
name##_insn:                      \
        insn    %xmm1, %xmm0;     \
        movq    %xmm0, %rax;      \
        EPILOGUE;                 \
        .size name, .-name

#define CMP(name, insn)           \
        .globl name;              \
        .type name,@function;     \
name:   PROLOGUE;                 \
        movq    $0x8D5, %rax;     \
        pushq   %rax;             \
        popfq;                    \
        .globl name##_insn;       \
name##_insn:                      \
        insn    %xmm1, %xmm0;     \
        pushfq;                   \
        popq    %rax;             \
        andq    $0x8D5, %rax;     \
        EPILOGUE;                 \
        .size name, .-name

/* integer -> float: xmm0 preloaded with b; source register is edi/rdi */
#define I2F(name, insn, reg)      \
        .globl name;              \
        .type name,@function;     \
name:   PROLOGUE;                 \
        movq    %rsi, %xmm0;      \
        .globl name##_insn;       \
name##_insn:                      \
        insn    reg, %xmm0;       \
        movq    %xmm0, %rax;      \
        EPILOGUE;                 \
        .size name, .-name

/* float -> integer; rax preloaded with b so that a fault can be seen not
 * to write the destination */
#define F2I(name, insn, reg)      \
        .globl name;              \
        .type name,@function;     \
name:   PROLOGUE;                 \
        movq    %rsi, %rax;       \
        .globl name##_insn;       \
name##_insn:                      \
        insn    %xmm0, reg;       \
        EPILOGUE;                 \
        .size name, .-name

/* FMA3 (Intel: vfmaddNNNsd xmm0, xmm1, xmm2) */
#define FMA(name, insn)           \
        .globl name;              \
        .type name,@function;     \
name:   PROLOGUE;                 \
        .globl name##_insn;       \
name##_insn:                      \
        insn    %xmm2, %xmm1, %xmm0; \
        movq    %xmm0, %rax;      \
        EPILOGUE;                 \
        .size name, .-name

/* roundss/roundsd with immediate imm: xmm0 <- round(xmm1); xmm0 preloaded with b */
#define ROUND(name, insn, imm)    \
        .globl name;              \
        .type name,@function;     \
name:   PROLOGUE;                 \
        movq    %rdi, %xmm1;      \
        movq    %rsi, %xmm0;      \
        .globl name##_insn;       \
name##_insn:                      \
        insn    $imm, %xmm1, %xmm0; \
        movq    %xmm0, %rax;      \
        EPILOGUE;                 \
        .size name, .-name

BIN(hw_addss, addss)
BIN(hw_addsd, addsd)
BIN(hw_subss, subss)
BIN(hw_subsd, subsd)
BIN(hw_mulss, mulss)
BIN(hw_mulsd, mulsd)
BIN(hw_divss, divss)
BIN(hw_divsd, divsd)
BIN(hw_minss, minss)
BIN(hw_minsd, minsd)
BIN(hw_maxss, maxss)
BIN(hw_maxsd, maxsd)
/* packed logical ops used for scalar sign-bit operations: xmm0 op xmm1 */
BIN(hw_andps, andps)
BIN(hw_xorps, xorps)
BIN(hw_orps,  orps)
BIN(hw_andnps, andnps)

UN(hw_sqrtss, sqrtss)
UN(hw_sqrtsd, sqrtsd)
UN(hw_cvtss2sd, cvtss2sd)
UN(hw_cvtsd2ss, cvtsd2ss)

CMP(hw_ucomiss, ucomiss)
CMP(hw_ucomisd, ucomisd)
CMP(hw_comiss, comiss)
CMP(hw_comisd, comisd)

I2F(hw_cvtsi2ss32, cvtsi2ssl, %edi)
I2F(hw_cvtsi2ss64, cvtsi2ssq, %rdi)
I2F(hw_cvtsi2sd32, cvtsi2sdl, %edi)
I2F(hw_cvtsi2sd64, cvtsi2sdq, %rdi)

F2I(hw_cvttss2si32, cvttss2si, %eax)
F2I(hw_cvttss2si64, cvttss2si, %rax)
F2I(hw_cvttsd2si32, cvttsd2si, %eax)
F2I(hw_cvttsd2si64, cvttsd2si, %rax)

ROUND(hw_roundss_00, roundss, 0x00)
ROUND(hw_roundss_01, roundss, 0x01)
ROUND(hw_roundss_02, roundss, 0x02)
ROUND(hw_roundss_03, roundss, 0x03)
ROUND(hw_roundss_04, roundss, 0x04)
ROUND(hw_roundss_05, roundss, 0x05)
ROUND(hw_roundss_06, roundss, 0x06)
ROUND(hw_roundss_07, roundss, 0x07)
ROUND(hw_roundss_08, roundss, 0x08)
ROUND(hw_roundss_09, roundss, 0x09)
ROUND(hw_roundss_0a, roundss, 0x0a)
ROUND(hw_roundss_0b, roundss, 0x0b)
ROUND(hw_roundss_0c, roundss, 0x0c)
ROUND(hw_roundss_0d, roundss, 0x0d)
ROUND(hw_roundss_0e, roundss, 0x0e)
ROUND(hw_roundss_0f, roundss, 0x0f)
ROUND(hw_roundss_14, roundss, 0x14)
ROUND(hw_roundss_37, roundss, 0x37)
ROUND(hw_roundss_f4, roundss, 0xf4)
ROUND(hw_roundss_8b, roundss, 0x8b)
ROUND(hw_roundsd_00, roundsd, 0x00)
ROUND(hw_roundsd_01, roundsd, 0x01)
ROUND(hw_roundsd_02, roundsd, 0x02)
ROUND(hw_roundsd_03, roundsd, 0x03)
ROUND(hw_roundsd_04, roundsd, 0x04)
ROUND(hw_roundsd_05, roundsd, 0x05)
ROUND(hw_roundsd_06, roundsd, 0x06)
ROUND(hw_roundsd_07, roundsd, 0x07)
ROUND(hw_roundsd_08, roundsd, 0x08)
ROUND(hw_roundsd_09, roundsd, 0x09)
ROUND(hw_roundsd_0a, roundsd, 0x0a)
ROUND(hw_roundsd_0b, roundsd, 0x0b)
ROUND(hw_roundsd_0c, roundsd, 0x0c)
ROUND(hw_roundsd_0d, roundsd, 0x0d)
ROUND(hw_roundsd_0e, roundsd, 0x0e)
ROUND(hw_roundsd_0f, roundsd, 0x0f)
ROUND(hw_roundsd_14, roundsd, 0x14)
ROUND(hw_roundsd_37, roundsd, 0x37)
ROUND(hw_roundsd_f4, roundsd, 0xf4)
ROUND(hw_roundsd_8b, roundsd, 0x8b)

F2I(hw_cvtss2si32, cvtss2si, %eax)
F2I(hw_cvtss2si64, cvtss2si, %rax)
F2I(hw_cvtsd2si32, cvtsd2si, %eax)
F2I(hw_cvtsd2si64, cvtsd2si, %rax)

FMA(hw_vfmadd132ss, vfmadd132ss)
FMA(hw_vfmadd213ss, vfmadd213ss)
FMA(hw_vfmadd231ss, vfmadd231ss)
FMA(hw_vfmadd132sd, vfmadd132sd)
FMA(hw_vfmadd213sd, vfmadd213sd)
FMA(hw_vfmadd231sd, vfmadd231sd)
FMA(hw_vfmsub213sd, vfmsub213sd)
FMA(hw_vfnmadd213sd, vfnmadd213sd)
FMA(hw_vfmsub213ss, vfmsub213ss)
FMA(hw_vfnmadd213ss, vfnmadd213ss)

        .section .note.GNU-stack,"",@progbits
