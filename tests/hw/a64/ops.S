/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE. */

/* Hand-written stubs executing exactly one A64 floating-point instruction
 * each (the AArch64 counterpart of tests/hw/ops.S).
 *
 * Signature of every stub (AAPCS64):
 *   void a64_<op>(struct a64_io *io);           x0 = io
 *
 *   struct a64_io {            offset
 *     uint64_t a, b, c;        0, 8, 16   operands (bit patterns)
 *     uint64_t pre;            24         destination preload
 *     uint64_t fpcr;           32         FPCR to load
 *     uint64_t fpsr_in;        40         FPSR to load (cumulative flags)
 *     uint64_t result;         48         out: destination after the insn
 *     uint64_t fpsr_out;       56         out: FPSR after the insn
 *     uint64_t fpcr_rb;        64         out: FPCR read back after loading
 *   };
 *
 * Register conventions (the instruction under test always sees exactly
 * these registers, so the C compiler cannot reorder operands):
 *   FP sources  : v1 = a (Vn), v2 = b (Vm), v3 = c (Va, the fused addend),
 *                 each loaded with `fmov dN, xM` (upper lanes zero).
 *   GPR source  : x1 = a (scvtf/ucvtf read w1 or x1).
 *   FP dest     : v0, preloaded with `fmov d0, pre`; result = d0 (64 bits,
 *                 so the zeroing of the bits above an H or S write shows).
 *   GPR dest    : x0, preloaded with pre; result = x0 (a W write
 *                 zero-extends, which shows).
 *   NZCV dest   : NZCV preloaded with pre<3:0> (N=8 Z=4 C=2 V=1);
 *                 result = NZCV as that 4-bit value.
 *   binary      : op d0, d1, d2           (d0 = a op b)
 *   unary       : op d0, d1
 *   fused       : op d0, d1, d2, d3       (fmadd: d0 = c + a*b)
 *   compare     : op d1, d2
 *   conversions : fcvt d0, s1; scvtf d0, x1; fcvtzs x0, d1; bfcvt h0, s1
 * (shown with d/s/x; the H, S, D, W, X variants are analogous).
 *
 * FPCR/FPSR handling: the caller's FPCR and FPSR are saved in x9/x10,
 * io->fpcr is written to FPCR (followed by ISB) and read back into
 * io->fpcr_rb, io->fpsr_in is written to FPSR, the instruction runs, FPSR
 * is stored to io->fpsr_out, and the caller's FPCR and FPSR are restored.
 * Nothing but the instruction under test executes between the FPSR write
 * and the FPSR read.  The label a64_<op>_insn marks the instruction (the
 * driver's SIGFPE handler and check-encodings.sh use it).
 *
 * Encodings that need FEAT_FP16 (half-precision arithmetic, compares and
 * integer conversions, frint*), FEAT_FRINTTS (frint32*, frint64*) or
 * FEAT_BF16 (bfcvt) are emitted with .inst, so the
 * file assembles with any ARMv8.0 assembler; each .inst carries its
 * mnemonic in a comment, and check-encodings.sh disassembles the built
 * object to confirm that every stub holds the instruction its name says.
 * The words were derived from the Arm ARM (DDI 0487) encoding tables:
 *   FP data-processing (2 source)  0x1E200800 | ftype<<22 | Rm<<16 | opc<<12 | Rn<<5 | Rd
 *   FP data-processing (1 source)  0x1E204000 | ftype<<22 | opc<<15 | Rn<<5 | Rd
 *   FP data-processing (3 source)  0x1F000000 | ftype<<22 | o1<<21 | Rm<<16 | o0<<15 | Ra<<10 | Rn<<5 | Rd
 *   FP compare                     0x1E202000 | ftype<<22 | Rm<<16 | Rn<<5 | opc2
 *   FP <-> integer conversion      sf<<31 | 0x1E200000 | ftype<<22 | rmode<<19 | opcode<<16 | Rn<<5 | Rd
 * with ftype 11 for half precision (01 for the bfcvt source form).
 */
        .text

        .macro  STUB name, kind, insn:vararg
        .globl  a64_\name
        .type   a64_\name, %function
        .p2align 2
a64_\name:
        mrs     x9, fpcr
        mrs     x10, fpsr
        mov     x16, x0
        ldp     x11, x12, [x16, #0]
        ldp     x13, x14, [x16, #16]
        fmov    d1, x11
        fmov    d2, x12
        fmov    d3, x13
        fmov    d0, x14
        mov     x1, x11
        mov     x0, x14
        and     x15, x14, #0xf
        lsl     x15, x15, #28
        msr     nzcv, x15
        ldp     x11, x12, [x16, #32]
        msr     fpcr, x11
        isb
        mrs     x13, fpcr
        str     x13, [x16, #64]
        msr     fpsr, x12
        .globl  a64_\name\()_insn
a64_\name\()_insn:
        \insn
        mrs     x12, fpsr
        mrs     x13, nzcv
        msr     fpcr, x9
        msr     fpsr, x10
        str     x12, [x16, #56]
        .ifc    \kind, v
        fmov    x11, d0
        .endif
        .ifc    \kind, x
        mov     x11, x0
        .endif
        .ifc    \kind, n
        lsr     x11, x13, #28
        .endif
        str     x11, [x16, #48]
        ret
        .size   a64_\name, .-a64_\name
        .endm

/* ---- single and double precision (FEAT_FP) ---- */

        .irp    op, fadd, fsub, fmul, fdiv, fnmul, fmin, fmax, fminnm, fmaxnm
        STUB    \op\()_s, v, \op s0, s1, s2
        STUB    \op\()_d, v, \op d0, d1, d2
        .endr

        .irp    op, fsqrt, fneg, fabs, frintn, frinta, frintp, frintm, frintz, frinti, frintx
        STUB    \op\()_s, v, \op s0, s1
        STUB    \op\()_d, v, \op d0, d1
        .endr

        .irp    op, fmadd, fmsub, fnmadd, fnmsub
        STUB    \op\()_s, v, \op s0, s1, s2, s3
        STUB    \op\()_d, v, \op d0, d1, d2, d3
        .endr

        .irp    op, fcmp, fcmpe
        STUB    \op\()_s, n, \op s1, s2
        STUB    \op\()_d, n, \op d1, d2
        .endr

/* fcvt between H, S and D needs only FEAT_FP */
        STUB    fcvt_h2s, v, fcvt s0, h1
        STUB    fcvt_h2d, v, fcvt d0, h1
        STUB    fcvt_s2h, v, fcvt h0, s1
        STUB    fcvt_s2d, v, fcvt d0, s1
        STUB    fcvt_d2h, v, fcvt h0, d1
        STUB    fcvt_d2s, v, fcvt s0, d1

        .irp    op, scvtf, ucvtf
        STUB    \op\()_w2s, v, \op s0, w1
        STUB    \op\()_w2d, v, \op d0, w1
        STUB    \op\()_x2s, v, \op s0, x1
        STUB    \op\()_x2d, v, \op d0, x1
        .endr

        .irp    op, fcvtzs, fcvtzu, fcvtns, fcvtnu, fcvtas, fcvtau, fcvtms, fcvtmu, fcvtps, fcvtpu
        STUB    \op\()_s2w, x, \op w0, s1
        STUB    \op\()_s2x, x, \op x0, s1
        STUB    \op\()_d2w, x, \op w0, d1
        STUB    \op\()_d2x, x, \op x0, d1
        .endr

/* ---- half precision (FEAT_FP16), as .inst ---- */

        STUB    fmul_h,   v, .inst 0x1EE20820  /* fmul   h0, h1, h2 */
        STUB    fdiv_h,   v, .inst 0x1EE21820  /* fdiv   h0, h1, h2 */
        STUB    fadd_h,   v, .inst 0x1EE22820  /* fadd   h0, h1, h2 */
        STUB    fsub_h,   v, .inst 0x1EE23820  /* fsub   h0, h1, h2 */
        STUB    fmax_h,   v, .inst 0x1EE24820  /* fmax   h0, h1, h2 */
        STUB    fmin_h,   v, .inst 0x1EE25820  /* fmin   h0, h1, h2 */
        STUB    fmaxnm_h, v, .inst 0x1EE26820  /* fmaxnm h0, h1, h2 */
        STUB    fminnm_h, v, .inst 0x1EE27820  /* fminnm h0, h1, h2 */
        STUB    fnmul_h,  v, .inst 0x1EE28820  /* fnmul  h0, h1, h2 */

        STUB    fabs_h,   v, .inst 0x1EE0C020  /* fabs   h0, h1 */
        STUB    fneg_h,   v, .inst 0x1EE14020  /* fneg   h0, h1 */
        STUB    fsqrt_h,  v, .inst 0x1EE1C020  /* fsqrt  h0, h1 */

        STUB    frintn_h, v, .inst 0x1EE44020  /* frintn h0, h1 */
        STUB    frintp_h, v, .inst 0x1EE4C020  /* frintp h0, h1 */
        STUB    frintm_h, v, .inst 0x1EE54020  /* frintm h0, h1 */
        STUB    frintz_h, v, .inst 0x1EE5C020  /* frintz h0, h1 */
        STUB    frinta_h, v, .inst 0x1EE64020  /* frinta h0, h1 */
        STUB    frintx_h, v, .inst 0x1EE74020  /* frintx h0, h1 */
        STUB    frinti_h, v, .inst 0x1EE7C020  /* frinti h0, h1 */

        STUB    fmadd_h,  v, .inst 0x1FC20C20  /* fmadd  h0, h1, h2, h3 */
        STUB    fmsub_h,  v, .inst 0x1FC28C20  /* fmsub  h0, h1, h2, h3 */
        STUB    fnmadd_h, v, .inst 0x1FE20C20  /* fnmadd h0, h1, h2, h3 */
        STUB    fnmsub_h, v, .inst 0x1FE28C20  /* fnmsub h0, h1, h2, h3 */

        STUB    fcmp_h,   n, .inst 0x1EE22020  /* fcmp   h1, h2 */
        STUB    fcmpe_h,  n, .inst 0x1EE22030  /* fcmpe  h1, h2 */

        STUB    scvtf_w2h, v, .inst 0x1EE20020 /* scvtf  h0, w1 */
        STUB    ucvtf_w2h, v, .inst 0x1EE30020 /* ucvtf  h0, w1 */
        STUB    scvtf_x2h, v, .inst 0x9EE20020 /* scvtf  h0, x1 */
        STUB    ucvtf_x2h, v, .inst 0x9EE30020 /* ucvtf  h0, x1 */

        STUB    fcvtns_h2w, x, .inst 0x1EE00020 /* fcvtns w0, h1 */
        STUB    fcvtnu_h2w, x, .inst 0x1EE10020 /* fcvtnu w0, h1 */
        STUB    fcvtas_h2w, x, .inst 0x1EE40020 /* fcvtas w0, h1 */
        STUB    fcvtau_h2w, x, .inst 0x1EE50020 /* fcvtau w0, h1 */
        STUB    fcvtps_h2w, x, .inst 0x1EE80020 /* fcvtps w0, h1 */
        STUB    fcvtpu_h2w, x, .inst 0x1EE90020 /* fcvtpu w0, h1 */
        STUB    fcvtms_h2w, x, .inst 0x1EF00020 /* fcvtms w0, h1 */
        STUB    fcvtmu_h2w, x, .inst 0x1EF10020 /* fcvtmu w0, h1 */
        STUB    fcvtzs_h2w, x, .inst 0x1EF80020 /* fcvtzs w0, h1 */
        STUB    fcvtzu_h2w, x, .inst 0x1EF90020 /* fcvtzu w0, h1 */
        STUB    fcvtns_h2x, x, .inst 0x9EE00020 /* fcvtns x0, h1 */
        STUB    fcvtnu_h2x, x, .inst 0x9EE10020 /* fcvtnu x0, h1 */
        STUB    fcvtas_h2x, x, .inst 0x9EE40020 /* fcvtas x0, h1 */
        STUB    fcvtau_h2x, x, .inst 0x9EE50020 /* fcvtau x0, h1 */
        STUB    fcvtps_h2x, x, .inst 0x9EE80020 /* fcvtps x0, h1 */
        STUB    fcvtpu_h2x, x, .inst 0x9EE90020 /* fcvtpu x0, h1 */
        STUB    fcvtms_h2x, x, .inst 0x9EF00020 /* fcvtms x0, h1 */
        STUB    fcvtmu_h2x, x, .inst 0x9EF10020 /* fcvtmu x0, h1 */
        STUB    fcvtzs_h2x, x, .inst 0x9EF80020 /* fcvtzs x0, h1 */
        STUB    fcvtzu_h2x, x, .inst 0x9EF90020 /* fcvtzu x0, h1 */

/* ---- round to 32- or 64-bit integral (FEAT_FRINTTS), as .inst ---- */

        STUB    frint32z_s, v, .inst 0x1E284020  /* frint32z s0, s1 */
        STUB    frint32x_s, v, .inst 0x1E28C020  /* frint32x s0, s1 */
        STUB    frint64z_s, v, .inst 0x1E294020  /* frint64z s0, s1 */
        STUB    frint64x_s, v, .inst 0x1E29C020  /* frint64x s0, s1 */
        STUB    frint32z_d, v, .inst 0x1E684020  /* frint32z d0, d1 */
        STUB    frint32x_d, v, .inst 0x1E68C020  /* frint32x d0, d1 */
        STUB    frint64z_d, v, .inst 0x1E694020  /* frint64z d0, d1 */
        STUB    frint64x_d, v, .inst 0x1E69C020  /* frint64x d0, d1 */

/* ---- bfloat16 (FEAT_BF16), as .inst ---- */

        STUB    bfcvt,    v, .inst 0x1E634020  /* bfcvt  h0, s1 */

        .section .note.GNU-stack,"",%progbits
