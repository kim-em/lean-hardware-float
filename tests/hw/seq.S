/* Copyright (c) 2026 the lean-x86-float contributors.
 * Released under the Apache License 2.0; see LICENSE. */

/* Consumer instruction sequences (X86Float/Consumer), as a compiler or a
 * hand-written runtime would emit them.  Same calling convention and MXCSR
 * handling as ops.S: rdi = a, rsi = b, ecx = MXCSR to load, r8 = where to
 * store MXCSR afterwards.  The whole sequence runs under the loaded MXCSR, so
 * the stored flags are the union over all of its instructions.  Results are
 * returned in rax (low 32 or 64 bits).
 */
        .text

#define COMMA ,

#define PROLOGUE                  \
        subq    $24, %rsp;        \
        stmxcsr 8(%rsp);          \
        movl    %ecx, 0(%rsp);    \
        movq    %rdi, %xmm0;      \
        movq    %rsi, %xmm1;      \
        pxor    %xmm2, %xmm2;     \
        ldmxcsr 0(%rsp)

#define EPILOGUE                  \
        stmxcsr 0(%r8);           \
        ldmxcsr 8(%rsp);          \
        addq    $24, %rsp;        \
        ret

#define FUNC(name)                \
        .globl name;              \
        .type name,@function;     \
name:

/* ---- unsigned integer -> float (Consumer/UIntToFloat.lean) ---- */

/* uint64 -> double: halve with a sticky bit when the top bit is set */
FUNC(hw_seq_u64tosd)
        PROLOGUE
        pxor     %xmm0, %xmm0
        testq    %rdi, %rdi
        js       1f
        cvtsi2sdq %rdi, %xmm0
        jmp      2f
1:      movq     %rdi, %rax
        shrq     $1, %rax
        andl     $1, %edi
        orq      %rdi, %rax
        cvtsi2sdq %rax, %xmm0
        addsd    %xmm0, %xmm0
2:      movq     %xmm0, %rax
        EPILOGUE
        .size hw_seq_u64tosd, .-hw_seq_u64tosd

/* uint64 -> float */
FUNC(hw_seq_u64toss)
        PROLOGUE
        pxor     %xmm0, %xmm0
        testq    %rdi, %rdi
        js       1f
        cvtsi2ssq %rdi, %xmm0
        jmp      2f
1:      movq     %rdi, %rax
        shrq     $1, %rax
        andl     $1, %edi
        orq      %rdi, %rax
        cvtsi2ssq %rax, %xmm0
        addss    %xmm0, %xmm0
2:      movd     %xmm0, %eax
        EPILOGUE
        .size hw_seq_u64toss, .-hw_seq_u64toss

/* uint32 -> double: zero-extend, then the signed 64-bit conversion */
FUNC(hw_seq_u32tosd)
        PROLOGUE
        pxor     %xmm0, %xmm0
        movl     %edi, %eax
        cvtsi2sdq %rax, %xmm0
        movq     %xmm0, %rax
        EPILOGUE
        .size hw_seq_u32tosd, .-hw_seq_u32tosd

/* uint32 -> float */
FUNC(hw_seq_u32toss)
        PROLOGUE
        pxor     %xmm0, %xmm0
        movl     %edi, %eax
        cvtsi2ssq %rax, %xmm0
        movd     %xmm0, %eax
        EPILOGUE
        .size hw_seq_u32toss, .-hw_seq_u32toss

/* ---- float -> uint64 (Consumer/FloatToUInt.lean) ---- */

/* double -> uint64: below 2^63 (or NaN) convert directly; otherwise
 * subtract 2^63, convert and flip the top bit */
FUNC(hw_seq_sd2u64)
        PROLOGUE
        comisd   TWO63_64(%rip), %xmm0
        jb       1f
        subsd    TWO63_64(%rip), %xmm0
        cvttsd2si %xmm0, %rax
        btcq     $63, %rax
        jmp      2f
1:      cvttsd2si %xmm0, %rax
2:
        EPILOGUE
        .size hw_seq_sd2u64, .-hw_seq_sd2u64

/* float -> uint64 */
FUNC(hw_seq_ss2u64)
        PROLOGUE
        comiss   TWO63_32(%rip), %xmm0
        jb       1f
        subss    TWO63_32(%rip), %xmm0
        cvttss2si %xmm0, %rax
        btcq     $63, %rax
        jmp      2f
1:      cvttss2si %xmm0, %rax
2:
        EPILOGUE
        .size hw_seq_ss2u64, .-hw_seq_ss2u64

/* ---- float -> int through double (Consumer/ViaF64.lean) ---- */

FUNC(hw_seq_ss2si32viasd)
        PROLOGUE
        cvtss2sd %xmm0, %xmm0
        cvttsd2si %xmm0, %eax
        EPILOGUE
        .size hw_seq_ss2si32viasd, .-hw_seq_ss2si32viasd

FUNC(hw_seq_ss2si64viasd)
        PROLOGUE
        cvtss2sd %xmm0, %xmm0
        cvttsd2si %xmm0, %rax
        EPILOGUE
        .size hw_seq_ss2si64viasd, .-hw_seq_ss2si64viasd

/* ---- fabs / fneg by masks (Consumer/Masks.lean) ---- */

FUNC(hw_seq_fabssd)
        PROLOGUE
        andpd    ABS64(%rip), %xmm0
        movq     %xmm0, %rax
        EPILOGUE
        .size hw_seq_fabssd, .-hw_seq_fabssd

FUNC(hw_seq_fnegsd)
        PROLOGUE
        xorpd    SIGN64(%rip), %xmm0
        movq     %xmm0, %rax
        EPILOGUE
        .size hw_seq_fnegsd, .-hw_seq_fnegsd

FUNC(hw_seq_fabsss)
        PROLOGUE
        andps    ABS32(%rip), %xmm0
        movd     %xmm0, %eax
        EPILOGUE
        .size hw_seq_fabsss, .-hw_seq_fabsss

FUNC(hw_seq_fnegss)
        PROLOGUE
        xorps    SIGN32(%rip), %xmm0
        movd     %xmm0, %eax
        EPILOGUE
        .size hw_seq_fnegss, .-hw_seq_fnegss

/* ---- fmin / fmax (Consumer/MinMax.lean); a in xmm0, b in xmm1 ---- */

/* MINMAX(name, mov, cmpunord, and, andn, or, minmax, combine, qnan, movout)
   No NaN reaches minsd/maxsd (which raise invalid for any NaN, quiet or not):
   when either argument is a NaN their operands are +0 and the result is x. */
#define MINMAX(name, mov, cmpunord, and, andn, or, mm, comb, qnan, out) \
FUNC(name)                                                              \
        PROLOGUE;                                                       \
        mov      %xmm0, %xmm2;     /* ma = isnan(a) */                  \
        cmpunord %xmm2, %xmm2;                                          \
        mov      %xmm1, %xmm3;     /* mb = isnan(b) */                  \
        cmpunord %xmm3, %xmm3;                                          \
        mov      %xmm2, %xmm4;     /* m = ma | mb */                    \
        or       %xmm3, %xmm4;                                          \
        and      qnan(%rip), %xmm2; /* a' = (ma & QNAN) | a */          \
        or       %xmm0, %xmm2;                                          \
        and      %xmm3, %xmm2;     /* x = (~mb & b) | (a' & mb) */      \
        andn     %xmm1, %xmm3;                                          \
        or       %xmm2, %xmm3;                                          \
        mov      %xmm4, %xmm5;     /* a0 = ~m & a */                    \
        andn     %xmm0, %xmm5;                                          \
        mov      %xmm4, %xmm6;     /* b0 = ~m & b */                    \
        andn     %xmm1, %xmm6;                                          \
        mov      %xmm5, %xmm7;     /* r = mm(a0, b0) comb mm(b0, a0) */ \
        mm       %xmm6, %xmm7;                                          \
        mm       %xmm5, %xmm6;                                          \
        comb     %xmm6, %xmm7;                                          \
        and      %xmm4, %xmm3;     /* res = (~m & r) | (x & m) */       \
        andn     %xmm7, %xmm4;                                          \
        or       %xmm3, %xmm4;                                          \
        mov      %xmm4, %xmm0;                                          \
        out;                                                            \
        EPILOGUE;                                                       \
        .size name, .-name

MINMAX(hw_seq_fminsd, movapd, cmpunordsd, andpd, andnpd, orpd, minsd, orpd, QNAN64, movq %xmm0 COMMA %rax)
MINMAX(hw_seq_fmaxsd, movapd, cmpunordsd, andpd, andnpd, orpd, maxsd, andpd, QNAN64, movq %xmm0 COMMA %rax)
MINMAX(hw_seq_fminss, movaps, cmpunordss, andps, andnps, orps, minss, orps, QNAN32, movd %xmm0 COMMA %eax)
MINMAX(hw_seq_fmaxss, movaps, cmpunordss, andps, andnps, orps, maxss, andps, QNAN32, movd %xmm0 COMMA %eax)

        .section .rodata
        .balign 16
TWO63_64: .quad 0x43E0000000000000, 0
ABS64:    .quad 0x7FFFFFFFFFFFFFFF, 0
SIGN64:   .quad 0x8000000000000000, 0
QNAN64:   .quad 0x0008000000000000, 0
TWO63_32: .long 0x5F000000, 0, 0, 0
ABS32:    .long 0x7FFFFFFF, 0, 0, 0
SIGN32:   .long 0x80000000, 0, 0, 0
QNAN32:   .long 0x00400000, 0, 0, 0

        .section .note.GNU-stack,"",@progbits
