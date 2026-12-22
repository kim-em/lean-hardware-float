/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/* x87 hardware differential-testing driver for lean-hardware-float
 * (tests/ORACLES.md).
 *
 * Reads commands from stdin, one per line, and writes one result line per
 * command to stdout.  All numbers are hexadecimal without a 0x prefix.
 *
 *   <op> <cw> <a>
 *       Execute the stub x87_<op> (see ops.S) on the operand a (in the
 *       op's memory format: 32, 64 or 80 bits, or a 16, 32 or 64-bit
 *       integer), after `fninit` and `fldcw cw`.
 *       Output:  "R <result> <sw>"
 *       where <result> is the destination in its memory format (80 bits
 *       for the register results, stored with fstp m80fp) and <sw> the
 *       status word read with fnstsw right after the instruction (with the
       exception flags of the result store ORed in, see ops.S).  The ops
       cvts128 and cvtu128 are the C compiler's long double to 128-bit
       integer conversions, not instructions (see below).
 *       The destination memory is prefilled with 0x5a bytes and only the
 *       destination's width is reported.
 *       <op> may carry the suffix `_late`: the deliberately broken stubs
 *       that read the status word after the result store (fault injection).
 *       cw must leave all six exception masks set (cw & 0x3f == 0x3f):
 *       unmasked exceptions are the `bin3` and `exec` commands' job;
 *       otherwise the output is "E unmasked <op>".
 *   <op2> <cw> <a> [<b> [<c>]]
 *       Execute the stub x87_<op2> of arith.S (or the libm
 *       call lib_fmal / lib_sqrtl, see below) on the operands a, b, c (as
 *       many as the op takes, each in its memory format; for the register
 *       forms a = ST(0) and b = ST(1)).
 *       Output:  "R <r0> <r1> <sw> <rflags> <tag> <sw'>"
 *       where <r0> and <r1> are what the stub left at out+0 and out+16 (the
 *       registers left on the stack, ST(0) first, stored with fstp m80fp,
 *       or a sequence's integer result), <sw> the status word as for <op>,
 *       <rflags> RFLAGS read at once after fcomi/fucomi, and <tag> and
 *       <sw'> the tag word and status word after the stub's stores (fnstenv;
 *       not for the libm calls).  A field the op does not produce is "-".
 *       Prefilled with 0x5a bytes.  <op2> may carry the suffix `_late`, as
 *       <op>, or `_pop`: the fault-injection stubs that pop once fewer
 *       (arith.S; the op itself where it does not pop).
 *   cpu
 *       Output: "C <vendor> ldbl=<LDBL_MANT_DIG>/<sizeof(long double)> <model name>"
 *   header
 *       The header of an observation report (PLAN.md, *Provenance of
 *       observed rules*), four lines starting with "# ": the CPU vendor,
 *       family, model, stepping and brand (cpuid), the microcode revision
 *       (/proc/cpuinfo), the kernel (uname), and the glibc and compiler
 *       that built and run this driver.  Then "H end".
 *   ops
 *       Output: "O <op> <op> ..." listing every op (without `_late`).
 *   ops2
 *       Output: "O <op2> <op2> ..." listing every arith.S op.
 *   bin2 <op2> <cw> <count>
 *       The binary form of <op2> (see bin2 below).  A malformed command
 *       or a short input stream ends the driver with status 1.
 *   bin3 <op3> <count>
 *       The stubs x87x_<op3> of exec.S under any control
 *       word and a preset status word, unmasked exceptions included (see
 *       bin3 below).  A malformed command or a short input stream ends the
 *       driver with status 1.
 *   exec <op3> <cw> <preset> <a> [<b>]
 *       The text form of one bin3 record, for replaying a mismatch: a is
 *       the m80fp ST(0) operand (0 for the loads), b the second operand in
 *       its width.  Output:
 *       "X <R6> <R7> <mem> <sw> <fsw> <ftw> <status> <rflags>"
 *       (the fields of the bin3 output record, in hex; mem "-" when the op
 *       has no memory destination).
 *   ops3
 *       Output: "O <op3> <op3> ..." listing every exec.S op.
 *   sweep <op> <cw> <start> <count>
 *       Run <op> (an op with an operand of at most 64 bits) on every
 *       operand a in [start, start + count) and write, for each, a 16-byte
 *       little-endian binary record to stdout: the 10 result bytes, the
 *       status word as uint16, and 4 zero bytes.  Used for the exhaustive
 *       2^32 sweeps of fld m32fp and fild m32int.
 *
 * Unknown ops produce "E unknown-op <op>", malformed lines "E bad-args <op>".
 * The caller's control word and MXCSR are restored by every stub.
 */
#define _GNU_SOURCE
#include <cpuid.h>
#include <fenv.h>
#include <math.h>
#include <float.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <ucontext.h>
#include <unistd.h>
#include <gnu/libc-version.h>
#include <sys/utsname.h>

typedef void (*stub_t)(const void *, void *, uint32_t, uint16_t *);

/* name, operand bytes, result bytes */
#define STUBS(X)                                                              \
  X(fld32, 4, 10) X(fld64, 8, 10) X(fld80, 10, 10)                            \
  X(fild16, 2, 10) X(fild32, 4, 10) X(fild64, 8, 10)                          \
  X(fst32, 10, 4) X(fstp32, 10, 4) X(fst64, 10, 8) X(fstp64, 10, 8)           \
  X(fist16, 10, 2) X(fist32, 10, 4)                                           \
  X(fistp16, 10, 2) X(fistp32, 10, 4) X(fistp64, 10, 8)                       \
  X(fisttp16, 10, 2) X(fisttp32, 10, 4) X(fisttp64, 10, 8)                    \
  X(fchs, 10, 10) X(fabs, 10, 10) X(fxam, 10, 10)                            \
  X(cvts128, 10, 16) X(cvtu128, 10, 16)

#define DECL(n, i, o)                                                         \
  extern void x87_##n(const void *, void *, uint32_t, uint16_t *);            \
  extern void x87_##n##_late(const void *, void *, uint32_t, uint16_t *);
STUBS(DECL)

/* cvts128, cvtu128: not x87 instructions but the C compiler's conversions
 * `(__int128)` and `(unsigned __int128)` of a `long double` (on x86-64
 * GCC and Clang, a call to the runtime's __fixxfti and __fixunsxfti), run
 * under the given control word.  The "status word" is the C exception flags
 * (fetestexcept, whose x86 bits are the status-word positions).  C11
 * 6.3.1.4p1 leaves an out-of-range conversion undefined, so the harness
 * only checks the in-range results: the value, and no invalid flag.  They
 * have no `_late` variant (the same function). */
typedef __int128 s128;
typedef unsigned __int128 u128;
__attribute__((noinline)) static s128 to_s128(volatile long double *x) { return (s128)*x; }
__attribute__((noinline)) static u128 to_u128(volatile long double *x) { return (u128)*x; }

static void c_conv(const void *in, void *out, uint32_t cw, uint16_t *sw, int sign) {
  uint16_t old, cw16 = (uint16_t)cw;
  volatile long double x;
  memset((void *)&x, 0, sizeof x);
  memcpy((void *)&x, in, 10);
  __asm__ volatile("fnstcw %0" : "=m"(old));
  __asm__ volatile("fldcw %0" : : "m"(cw16));
  feclearexcept(FE_ALL_EXCEPT);
  u128 r = sign ? (u128)to_s128(&x) : to_u128(&x);
  int fl = fetestexcept(FE_ALL_EXCEPT);
  __asm__ volatile("fldcw %0" : : "m"(old));
  feclearexcept(FE_ALL_EXCEPT);
  memcpy(out, &r, 16);
  *sw = (uint16_t)(fl & 0x3f);
}
void x87_cvts128(const void *in, void *out, uint32_t cw, uint16_t *sw) { c_conv(in, out, cw, sw, 1); }
void x87_cvtu128(const void *in, void *out, uint32_t cw, uint16_t *sw) { c_conv(in, out, cw, sw, 0); }
void x87_cvts128_late(const void *in, void *out, uint32_t cw, uint16_t *sw) { c_conv(in, out, cw, sw, 1); }
void x87_cvtu128_late(const void *in, void *out, uint32_t cw, uint16_t *sw) { c_conv(in, out, cw, sw, 0); }

/* arith.S.  name, operand bytes (a, b, c), result bytes
 * (r0, r1), RFLAGS reported, constant m32fp operand put at in+16 (0 if
 * none: the sequences' 2^64 and 2^63). */
#define STUBS2(X)                                                             \
  X(fadd_st0i, 10, 10, 0, 10, 10, 0, 0) X(fadd_sti0, 10, 10, 0, 10, 10, 0, 0) \
  X(faddp, 10, 10, 0, 10, 0, 0, 0) X(fadd_m32, 10, 4, 0, 10, 0, 0, 0)         \
  X(fadd_m64, 10, 8, 0, 10, 0, 0, 0) X(fiadd_m16, 10, 2, 0, 10, 0, 0, 0)      \
  X(fiadd_m32, 10, 4, 0, 10, 0, 0, 0)                                         \
  X(fmul_st0i, 10, 10, 0, 10, 10, 0, 0) X(fmul_sti0, 10, 10, 0, 10, 10, 0, 0) \
  X(fmulp, 10, 10, 0, 10, 0, 0, 0) X(fmul_m32, 10, 4, 0, 10, 0, 0, 0)         \
  X(fmul_m64, 10, 8, 0, 10, 0, 0, 0) X(fimul_m16, 10, 2, 0, 10, 0, 0, 0)      \
  X(fimul_m32, 10, 4, 0, 10, 0, 0, 0)                                         \
  X(fsub_st0i, 10, 10, 0, 10, 10, 0, 0) X(fsub_sti0, 10, 10, 0, 10, 10, 0, 0) \
  X(fsubp, 10, 10, 0, 10, 0, 0, 0) X(fsub_m32, 10, 4, 0, 10, 0, 0, 0)         \
  X(fsub_m64, 10, 8, 0, 10, 0, 0, 0) X(fisub_m16, 10, 2, 0, 10, 0, 0, 0)      \
  X(fisub_m32, 10, 4, 0, 10, 0, 0, 0)                                         \
  X(fsubr_st0i, 10, 10, 0, 10, 10, 0, 0) X(fsubr_sti0, 10, 10, 0, 10, 10, 0, 0) \
  X(fsubrp, 10, 10, 0, 10, 0, 0, 0) X(fsubr_m32, 10, 4, 0, 10, 0, 0, 0)       \
  X(fsubr_m64, 10, 8, 0, 10, 0, 0, 0) X(fisubr_m16, 10, 2, 0, 10, 0, 0, 0)    \
  X(fisubr_m32, 10, 4, 0, 10, 0, 0, 0)                                        \
  X(fdiv_st0i, 10, 10, 0, 10, 10, 0, 0) X(fdiv_sti0, 10, 10, 0, 10, 10, 0, 0) \
  X(fdivp, 10, 10, 0, 10, 0, 0, 0) X(fdiv_m32, 10, 4, 0, 10, 0, 0, 0)         \
  X(fdiv_m64, 10, 8, 0, 10, 0, 0, 0) X(fidiv_m16, 10, 2, 0, 10, 0, 0, 0)      \
  X(fidiv_m32, 10, 4, 0, 10, 0, 0, 0)                                         \
  X(fdivr_st0i, 10, 10, 0, 10, 10, 0, 0) X(fdivr_sti0, 10, 10, 0, 10, 10, 0, 0) \
  X(fdivrp, 10, 10, 0, 10, 0, 0, 0) X(fdivr_m32, 10, 4, 0, 10, 0, 0, 0)       \
  X(fdivr_m64, 10, 8, 0, 10, 0, 0, 0) X(fidivr_m16, 10, 2, 0, 10, 0, 0, 0)    \
  X(fidivr_m32, 10, 4, 0, 10, 0, 0, 0)                                        \
  X(fsqrt, 10, 0, 0, 10, 0, 0, 0) X(ftst, 10, 0, 0, 10, 0, 0, 0)              \
  X(frndint, 10, 0, 0, 10, 0, 0, 0)                                          \
  X(fcom_st1, 10, 10, 0, 10, 10, 0, 0) X(fcomp_st1, 10, 10, 0, 10, 0, 0, 0)   \
  X(fcompp, 10, 10, 0, 0, 0, 0, 0)                                            \
  X(fcom_m32, 10, 4, 0, 10, 0, 0, 0) X(fcom_m64, 10, 8, 0, 10, 0, 0, 0)       \
  X(fcomp_m32, 10, 4, 0, 0, 0, 0, 0) X(fcomp_m64, 10, 8, 0, 0, 0, 0, 0)       \
  X(fucom_st1, 10, 10, 0, 10, 10, 0, 0) X(fucomp_st1, 10, 10, 0, 10, 0, 0, 0) \
  X(fucompp, 10, 10, 0, 0, 0, 0, 0)                                           \
  X(fcomi, 10, 10, 0, 10, 10, 1, 0) X(fcomip, 10, 10, 0, 10, 0, 1, 0)         \
  X(fucomi, 10, 10, 0, 10, 10, 1, 0) X(fucomip, 10, 10, 0, 10, 0, 1, 0)       \
  X(fcomi_c1, 10, 10, 0, 10, 10, 1, 0) X(fcomip_c1, 10, 10, 0, 10, 0, 1, 0)   \
  X(fucomi_c1, 10, 10, 0, 10, 10, 1, 0) X(fucomip_c1, 10, 10, 0, 10, 0, 1, 0) \
  X(seq_u64told, 8, 0, 0, 10, 0, 0, 0x5F800000)                               \
  X(seq_ldtou64, 10, 0, 0, 8, 0, 0, 0x5F000000)                               \
  X(seq_ldtou64c, 10, 0, 0, 8, 0, 0, 0x5F000000)                              \
  X(seq_trunc16, 10, 0, 0, 2, 0, 0, 0) X(seq_trunc32, 10, 0, 0, 4, 0, 0, 0)   \
  X(seq_trunc64, 10, 0, 0, 8, 0, 0, 0)                                        \
  X(lib_fmal, 10, 10, 10, 10, 0, 0, 0) X(lib_sqrtl, 10, 0, 0, 10, 0, 0, 0)     \
  X(fscale, 10, 10, 0, 10, 10, 0, 0) X(fscale_p0, 10, 10, 0, 10, 10, 0, 0)    \
  X(fxtract, 10, 0, 0, 10, 10, 0, 0) X(fxtract_p0, 10, 0, 0, 10, 10, 0, 0)    \
  X(fprem, 10, 10, 0, 10, 10, 0, 0) X(fprem_p0, 10, 10, 0, 10, 10, 0, 0)      \
  X(fprem1, 10, 10, 0, 10, 10, 0, 0) X(fprem1_p0, 10, 10, 0, 10, 10, 0, 0)

#define DECL2(n, a, b, c, r0, r1, rf, k)                                      \
  extern void x87_##n(const void *, void *, uint32_t, uint16_t *);            \
  extern void x87_##n##_late(const void *, void *, uint32_t, uint16_t *);
STUBS2(DECL2)

/* lib_fmal, lib_sqrtl: glibc's fmal and sqrtl as black-box oracles
 * (tests/ORACLES.md, x87 arithmetic), called through volatile pointers so that the compiler cannot
 * expand them inline.  The x87 control word is set to cw and MXCSR's
 * rounding control to the same direction (fesetround), every flag of both
 * units is cleared (feclearexcept and fnclex, the latter for DE), and the
 * "status word" reported is the OR of the x87 status word's and MXCSR's
 * six flags after the call (bits 0-5 have the same meaning in both). */
static long double (*volatile fmal_p)(long double, long double, long double) = fmal;
static long double (*volatile sqrtl_p)(long double) = sqrtl;

static void libm_call(const void *in, void *out, uint32_t cw, uint16_t *sw, int which) {
  long double a, b, c, r;
  uint16_t oldcw, cw16 = (uint16_t)cw, st;
  uint32_t oldmx, mx;
  static const int modes[4] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
  memset(&a, 0, sizeof a); memset(&b, 0, sizeof b); memset(&c, 0, sizeof c);
  memcpy(&a, in, 10); memcpy(&b, (const char *)in + 16, 10); memcpy(&c, (const char *)in + 32, 10);
  __asm__ volatile("fnstcw %0" : "=m"(oldcw));
  __asm__ volatile("stmxcsr %0" : "=m"(oldmx));
  fesetround(modes[(cw >> 10) & 3]);
  __asm__ volatile("fldcw %0" : : "m"(cw16));
  feclearexcept(FE_ALL_EXCEPT);
  __asm__ volatile("fnclex");
  __asm__ volatile("stmxcsr %0" : "=m"(mx));
  mx &= ~0x3fu;
  __asm__ volatile("ldmxcsr %0" : : "m"(mx));
  r = which ? sqrtl_p(a) : fmal_p(a, b, c);
  __asm__ volatile("fnstsw %0" : "=m"(st));
  __asm__ volatile("stmxcsr %0" : "=m"(mx));
  __asm__ volatile("fnclex");
  __asm__ volatile("fldcw %0" : : "m"(oldcw));
  __asm__ volatile("ldmxcsr %0" : : "m"(oldmx));
  memcpy(out, &r, 10);
  *sw = (uint16_t)((st | mx) & 0x3f);
}
void x87_lib_fmal(const void *in, void *out, uint32_t cw, uint16_t *sw) { libm_call(in, out, cw, sw, 0); }
void x87_lib_sqrtl(const void *in, void *out, uint32_t cw, uint16_t *sw) { libm_call(in, out, cw, sw, 1); }
void x87_lib_fmal_late(const void *in, void *out, uint32_t cw, uint16_t *sw) { libm_call(in, out, cw, sw, 0); }
void x87_lib_sqrtl_late(const void *in, void *out, uint32_t cw, uint16_t *sw) { libm_call(in, out, cw, sw, 1); }

struct entry2 { const char *name; stub_t fn, late; int in[3], r0, r1, rflags; uint32_t konst; };
#define ENT2(n, a, b, c, r0, r1, rf, k) { #n, x87_##n, x87_##n##_late, { a, b, c }, r0, r1, rf, k },
static const struct entry2 table2[] = { STUBS2(ENT2) };
#define NTABLE2 (sizeof table2 / sizeof table2[0])

/* The `_pop` stubs of arith.S (fault injection): each popping form with one
 * pop fewer.  `<op2>_pop` of an op without one is the op itself. */
#define POPS(X)                                                               \
  X(faddp) X(fmulp) X(fsubp) X(fsubrp) X(fdivp) X(fdivrp)                     \
  X(fcomp_st1) X(fucomp_st1) X(fcompp) X(fucompp) X(fcomp_m32) X(fcomp_m64)   \
  X(fcomip) X(fucomip) X(fcomip_c1) X(fucomip_c1)
#define DECLP(n) extern void x87_##n##_pop(const void *, void *, uint32_t, uint16_t *);
POPS(DECLP)
struct entryp { const char *name; stub_t fn; };
#define ENTP(n) { #n, x87_##n##_pop },
static const struct entryp tablep[] = { POPS(ENTP) };

/* The stub of variant v (0: the op, 1: `_late`, 2: `_pop`). */
static stub_t stub2(const struct entry2 *e, int v) {
  if (v == 1) return e->late;
  if (v == 2)
    for (size_t i = 0; i < sizeof tablep / sizeof tablep[0]; i++)
      if (strcmp(tablep[i].name, e->name) == 0) return tablep[i].fn;
  return e->fn;
}

/* The arith.S stubs report the stack after their stores (out+40, out+42);
 * the libm calls do not. */
static int has_stack(const struct entry2 *e) { return strncmp(e->name, "lib_", 4) != 0; }

struct entry { const char *name; stub_t fn, late; int in, out; };
#define ENT(n, i, o) { #n, x87_##n, x87_##n##_late, i, o },
static const struct entry table[] = { STUBS(ENT) };
#define NTABLE (sizeof table / sizeof table[0])

static void print_cpu(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  char vendor[13] = {0};
  __get_cpuid(0, &a, &b, &c, &d);
  memcpy(vendor, &b, 4); memcpy(vendor + 4, &d, 4); memcpy(vendor + 8, &c, 4);
  char model[49] = {0};
  for (unsigned i = 0; i < 3; i++) {
    __get_cpuid(0x80000002 + i, &a, &b, &c, &d);
    memcpy(model + 16 * i, &a, 4); memcpy(model + 16 * i + 4, &b, 4);
    memcpy(model + 16 * i + 8, &c, 4); memcpy(model + 16 * i + 12, &d, 4);
  }
  char *m = model; while (*m == ' ') m++;
  printf("C %s ldbl=%d/%d %s\n", vendor, LDBL_MANT_DIG, (int)sizeof(long double), m);
}

static void print_header(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  char vendor[13] = {0}, brand[49] = {0};
  __get_cpuid(0, &a, &b, &c, &d);
  memcpy(vendor, &b, 4); memcpy(vendor + 4, &d, 4); memcpy(vendor + 8, &c, 4);
  __get_cpuid(1, &a, &b, &c, &d);
  unsigned eax1 = a, fam = (a >> 8) & 0xf, mod = (a >> 4) & 0xf, step = a & 0xf;
  if (fam == 0xf) fam += (a >> 20) & 0xff;
  if (fam >= 6) mod |= ((a >> 16) & 0xf) << 4;
  for (unsigned i = 0; i < 3; i++) {
    __get_cpuid(0x80000002 + i, &a, &b, &c, &d);
    memcpy(brand + 16 * i, &a, 4); memcpy(brand + 16 * i + 4, &b, 4);
    memcpy(brand + 16 * i + 8, &c, 4); memcpy(brand + 16 * i + 12, &d, 4);
  }
  char *m = brand; while (*m == ' ') m++;
  char mc[64] = "not found", line[256];
  FILE *f = fopen("/proc/cpuinfo", "r");
  while (f && fgets(line, sizeof line, f))
    if (strncmp(line, "microcode", 9) == 0) {
      char *p = strchr(line, ':');
      if (p) { snprintf(mc, sizeof mc, "%s", p + 2); mc[strcspn(mc, "\n")] = 0; }
      break;
    }
  if (f) fclose(f);
  struct utsname u; uname(&u);
  printf("# cpu vendor=%s family=0x%x model=0x%x stepping=%u brand=%s cpuid1.eax=%08x\n",
         vendor, fam, mod, step, m, eax1);
  printf("# microcode %s\n", mc);
  printf("# kernel %s %s\n", u.sysname, u.release);
#if defined(__clang__)
  printf("# glibc %s, driver built by clang %s\n", gnu_get_libc_version(), __clang_version__);
#else
  printf("# glibc %s, driver built by gcc %s\n", gnu_get_libc_version(), __VERSION__);
#endif
  printf("H end\n");
}

/* Parse a hex number of up to 32 digits into 16 little-endian bytes. */
static int parse_hex(const char *s, uint8_t out[16]) {
  memset(out, 0, 16);
  size_t n = strlen(s);
  if (n == 0 || n > 32) return 0;
  for (size_t k = 0; k < n; k++) {
    char ch = s[n - 1 - k];
    int v;
    if (ch >= '0' && ch <= '9') v = ch - '0';
    else if (ch >= 'a' && ch <= 'f') v = ch - 'a' + 10;
    else if (ch >= 'A' && ch <= 'F') v = ch - 'A' + 10;
    else return 0;
    out[k / 2] |= (uint8_t)(v << (4 * (k % 2)));
  }
  return 1;
}

/* Bytes beyond the operand width must be zero. */
static int fits(const uint8_t v[16], int width) {
  for (int k = width; k < 16; k++) if (v[k]) return 0;
  return 1;
}

static void print_hex(const uint8_t *v, int width) {
  int k = width - 1;
  while (k > 0 && v[k] == 0) k--;
  printf("%x", v[k]);
  for (k--; k >= 0; k--) printf("%02x", v[k]);
}

static const struct entry *find(const char *name, int *late) {
  size_t n = strlen(name);
  *late = n > 5 && strcmp(name + n - 5, "_late") == 0;
  size_t base = *late ? n - 5 : n;
  for (size_t i = 0; i < NTABLE; i++)
    if (strlen(table[i].name) == base && strncmp(name, table[i].name, base) == 0)
      return &table[i];
  return NULL;
}

static const struct entry2 *find2(const char *name, int *late) {
  size_t n = strlen(name);
  *late = n > 5 && strcmp(name + n - 5, "_late") == 0 ? 1
        : n > 4 && strcmp(name + n - 4, "_pop") == 0 ? 2 : 0;
  size_t base = *late == 1 ? n - 5 : *late == 2 ? n - 4 : n;
  for (size_t i = 0; i < NTABLE2; i++)
    if (strlen(table2[i].name) == base && strncmp(name, table2[i].name, base) == 0)
      return &table2[i];
  return NULL;
}

/* <op2> <cw> <a> [<b> [<c>]]: args[0..nargs) are the operand strings. */
static void run2(const struct entry2 *e, int late, const char *op, const char *cws, char args[3][64], int nargs) {
  uint8_t cwv[16];
  uint8_t in[48] __attribute__((aligned(16)));
  uint8_t out[48] __attribute__((aligned(16)));
  int need = 0;
  for (int k = 0; k < 3; k++) if (e->in[k]) need++;
  if (nargs != need || !parse_hex(cws, cwv) || !fits(cwv, 2)) { printf("E bad-args %s\n", op); return; }
  memset(in, 0, sizeof in);
  for (int k = 0; k < need; k++) {
    uint8_t v[16];
    if (!parse_hex(args[k], v) || !fits(v, e->in[k])) { printf("E bad-args %s\n", op); return; }
    memcpy(in + 16 * k, v, 16);
  }
  if (e->konst) memcpy(in + 16, &e->konst, 4);
  uint32_t cw = (uint32_t)cwv[0] | ((uint32_t)cwv[1] << 8);
  if ((cw & 0x3f) != 0x3f) { printf("E unmasked %s\n", op); return; }
  memset(out, 0x5a, sizeof out);
  uint16_t sw = 0;
  stub2(e, late)(in, out, cw, &sw);
  printf("R ");
  if (e->r0) print_hex(out, e->r0); else printf("-");
  printf(" ");
  if (e->r1) print_hex(out + 16, e->r1); else printf("-");
  printf(" %x ", sw);
  if (e->rflags) { uint64_t f; memcpy(&f, out + 32, 8); printf("%llx", (unsigned long long)(f & 0xfff)); }
  else printf("-");
  if (has_stack(e)) {
    uint16_t tag, fsw;
    memcpy(&tag, out + 40, 2); memcpy(&fsw, out + 42, 2);
    printf(" %x %x\n", tag, fsw);
  } else printf(" - -\n");
}

/* bin2 <op2> <cw> <count>: then count 48-byte records on stdin (a, b, c at
 * offsets 0, 16, 32, each little-endian in its memory format, zero beyond
 * the operand width); writes count 48-byte records to stdout: r0 at 0 and
 * r1 at 16 (the stub's out+0 and out+16, bytes beyond the result width
 * zero), the status word (uint16) at 32, a presence byte at 34 (bit 0: r0,
 * bit 1: r1, bit 2: rflags, bit 3: the stack after the stores; bit 7: the
 * record's operands did not fit their widths, nothing was run), a zero at
 * 35, the tag word and the status word after the stub's stores (uint16) at
 * 36 and 38, and RFLAGS & 0xfff (uint64) at 40.  The binary form of <op2>,
 * for the harness's throughput. */
static int bin2(const struct entry2 *e, int late, uint32_t cw, uint64_t count) {
  static uint8_t ibuf[48 * 1024], obuf[48 * 1024];
  stub_t fn = stub2(e, late);
  int st = has_stack(e);
  while (count > 0) {
    size_t n = count < 1024 ? (size_t)count : 1024;
    if (fread(ibuf, 48, n, stdin) != n) return 0;
    for (size_t i = 0; i < n; i++) {
      uint8_t in[48] __attribute__((aligned(16)));
      uint8_t out[48] __attribute__((aligned(16)));
      uint8_t *o = obuf + 48 * i;
      memcpy(in, ibuf + 48 * i, 48);
      memset(o, 0, 48);
      int ok = 1;
      for (int k = 0; k < 3; k++) if (!fits(in + 16 * k, e->in[k])) ok = 0;
      if (!ok) { o[34] = 0x80; continue; }
      if (e->konst) memcpy(in + 16, &e->konst, 4);
      memset(out, 0x5a, sizeof out);
      uint16_t sw = 0;
      fn(in, out, cw, &sw);
      memcpy(o, out, (size_t)e->r0);
      memcpy(o + 16, out + 16, (size_t)e->r1);
      memcpy(o + 32, &sw, 2);
      o[34] = (uint8_t)((e->r0 ? 1 : 0) | (e->r1 ? 2 : 0) | (e->rflags ? 4 : 0) | (st ? 8 : 0));
      if (st) memcpy(o + 36, out + 40, 4);
      if (e->rflags) { uint64_t f; memcpy(&f, out + 32, 8); f &= 0xfff; memcpy(o + 40, &f, 8); }
    }
    fwrite(obuf, 48, n, stdout);
    count -= n;
  }
  fflush(stdout);
  return 1;
}

/* ---- exec.S under any control word (bin3, exec) ----------
 *
 * Unmasked exceptions.  An unmasked exception that an instruction raises is
 * pending after it and is delivered as SIGFPE at the next waiting
 * instruction: the stub's fwait, after it has stored the status word
 * (fnstsw), RFLAGS and its fxsave image, none of which wait.  The SIGFPE
 * handler (SA_SIGINFO) checks that the fault is at the stub's fwait (the
 * opcode byte at RIP is 0x9B, and a stub is running), copies the x87 state
 * of the signal context (uc_mcontext.fpregs, the fxsave layout), and
 * returns to the instruction after the fwait: the stub's non-waiting
 * fninit, which discards the pending exception.  A fault anywhere else
 * ends the driver with status 3.  So a case without a fault costs no
 * signal, and no sigsetjmp.
 *
 * The record's x87 state is the signal context's when a fault was
 * delivered, else the stub's own fxsave image; with a fault the two must
 * agree (status word, abridged tag word, the eight registers), else
 * status bit 1 is set. */

/* name, width of b at in+16 (10 for the register forms, 0 if none), width
 * of the memory destination (0 if none). */
#define ARITH3(X, n)                                                          \
  X(f##n##_st0i, 10, 0) X(f##n##_sti0, 10, 0) X(f##n##p, 10, 0)               \
  X(f##n##_m32, 4, 0) X(f##n##_m64, 8, 0) X(fi##n##_m16, 2, 0) X(fi##n##_m32, 4, 0)
#define STUBS3(X)                                                             \
  ARITH3(X, add) ARITH3(X, mul) ARITH3(X, sub) ARITH3(X, subr)                \
  ARITH3(X, div) ARITH3(X, divr)                                              \
  X(fsqrt, 0, 0) X(fchs, 0, 0) X(fabs, 0, 0) X(fxam, 0, 0) X(ftst, 0, 0)      \
  X(frndint, 0, 0)                                                            \
  X(fcom_st1, 10, 0) X(fcomp_st1, 10, 0) X(fcompp, 10, 0)                     \
  X(fcom_m32, 4, 0) X(fcom_m64, 8, 0) X(fcomp_m32, 4, 0) X(fcomp_m64, 8, 0)   \
  X(fucom_st1, 10, 0) X(fucomp_st1, 10, 0) X(fucompp, 10, 0)                  \
  X(fcomi, 10, 0) X(fcomip, 10, 0) X(fucomi, 10, 0) X(fucomip, 10, 0)         \
  X(fld32, 4, 0) X(fld64, 8, 0) X(fild16, 2, 0) X(fild32, 4, 0) X(fild64, 8, 0) X(fld80, 10, 0) \
  X(fst32, 0, 4) X(fstp32, 0, 4) X(fst64, 0, 8) X(fstp64, 0, 8) X(fstp80, 0, 10) \
  X(fist16, 0, 2) X(fist32, 0, 4) X(fistp16, 0, 2) X(fistp32, 0, 4)           \
  X(fistp64, 0, 8) X(fisttp16, 0, 2) X(fisttp32, 0, 4) X(fisttp64, 0, 8)

#define DECL3(n, b, d) extern void x87x_##n(const void *, void *, uint32_t, uint16_t *);
STUBS3(DECL3)
struct entry3 { const char *name; stub_t fn; int bw, dw; };
#define ENT3(n, b, d) { #n, x87x_##n, b, d },
static const struct entry3 table3[] = { STUBS3(ENT3) };
#define NTABLE3 (sizeof table3 / sizeof table3[0])

static const struct entry3 *find3(const char *name) {
  for (size_t i = 0; i < NTABLE3; i++) if (strcmp(table3[i].name, name) == 0) return &table3[i];
  return NULL;
}

static volatile sig_atomic_t in_stub3, fault3;
static uint8_t ctx3[512];

static void on_fpe3(int sig, siginfo_t *si, void *ucv) {
  (void)sig; (void)si;
  ucontext_t *uc = ucv;
  const uint8_t *rip = (const uint8_t *)uc->uc_mcontext.gregs[REG_RIP];
  if (!in_stub3 || *rip != 0x9b) {
    static const char msg[] = "x87-hw: SIGFPE outside a stub's fwait\n";
    if (write(2, msg, sizeof msg - 1) < 0) {}
    _exit(3);
  }
  memcpy(ctx3, uc->uc_mcontext.fpregs, 512);
  fault3 = 1;
  uc->uc_mcontext.gregs[REG_RIP] += 1;   /* past the fwait, to fninit */
}

static void install3(void) {
  static int done;
  if (done) return;
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_fpe3;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGFPE, &sa, NULL);
  done = 1;
}

/* The memory destination's sentinel: a signalling NaN of its width for
 * m32/m64 (m32 0x7F8A5A5A, m64 0x7FF5A5A5A5A5A5A5, also for the integer
 * stores of those widths), 0x5A5A for m16, and for m80 the register
 * sentinel 7FFF:A5A5A5A5A5A5A5A5. */
static void memsent3(uint8_t *m, int w) {
  if (w == 2) { m[0] = 0x5a; m[1] = 0x5a; }
  else if (w == 4) { uint32_t v = 0x7f8a5a5au; memcpy(m, &v, 4); }
  else if (w == 8) { uint64_t v = 0x7ff5a5a5a5a5a5a5ull; memcpy(m, &v, 8); }
  else if (w == 10) { static const uint8_t r[10] = { 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xff, 0x7f }; memcpy(m, r, 10); }
}

/* One case: in (64 bytes: a at 0, b at 16, preset at 32), cw; writes the
 * 64-byte output record o: R6 at 0, R7 at 16 (10 bytes each), the memory
 * destination at 32 (its width), the status word at once after the
 * instruction (fnstsw) at 42, the status word of the x87 state at 44, the
 * abridged tag word at 46, a status byte at 47 (bit 0: SIGFPE delivered at
 * the fwait; bit 1: the signal context's state differs from the stub's
 * fxsave image; bit 7: the operands did not fit, nothing was run), RFLAGS
 * & 0xFFF at 48 (uint16). */
static void run3(const struct entry3 *e, const uint8_t *rec, uint32_t cw, uint8_t *o) {
  static uint8_t in[64] __attribute__((aligned(64)));
  static uint8_t out[1024] __attribute__((aligned(64)));
  memset(o, 0, 64);
  memcpy(in, rec, 48);
  uint16_t preset; memcpy(&preset, in + 32, 2);
  if (!fits(in, 10) || !fits(in + 16, e->bw) || (preset & 0x3800)) { o[47] = 0x80; return; }
  memset(out, 0, 32);
  memsent3(out, e->dw);
  static volatile uint16_t sw;
  sw = 0xeeee;
  fault3 = 0;
  in_stub3 = 1;
  e->fn(in, out, cw, (uint16_t *)&sw);
  in_stub3 = 0;
  const uint8_t *img = fault3 ? ctx3 : out + 32;
  int differ = 0;
  if (fault3) {
    if (memcmp(out + 32 + 2, ctx3 + 2, 2) || out[32 + 4] != ctx3[4]) differ = 1;
    for (int i = 0; i < 8; i++) if (memcmp(out + 32 + 32 + 16 * i, ctx3 + 32 + 16 * i, 10)) differ = 1;
  }
  uint16_t fsw; memcpy(&fsw, img + 2, 2);
  int top = (fsw >> 11) & 7;
  /* physical register k is ST((k - TOP) & 7), at 32 + 16 i in the image */
  memcpy(o, img + 32 + 16 * ((6 - top) & 7), 10);
  memcpy(o + 16, img + 32 + 16 * ((7 - top) & 7), 10);
  memcpy(o + 32, out, (size_t)e->dw);
  uint16_t s = sw; memcpy(o + 42, &s, 2);
  memcpy(o + 44, &fsw, 2);
  o[46] = img[4];
  o[47] = (uint8_t)((fault3 ? 1 : 0) | (differ ? 2 : 0));
  uint64_t f; memcpy(&f, out + 16, 8);
  uint16_t f16 = (uint16_t)(f & 0xfff); memcpy(o + 48, &f16, 2);
}

/* bin3 <op3> <count>: then count 48-byte records on stdin (a at 0, b at 16,
 * each little-endian in its memory format and zero beyond its width; the
 * preset status word at 32 and the control word at 34, uint16; zero
 * beyond); writes count 64-byte output records (run3). */
static int bin3(const struct entry3 *e, uint64_t count) {
  static uint8_t ibuf[48 * 1024], obuf[64 * 1024];
  install3();
  while (count > 0) {
    size_t n = count < 1024 ? (size_t)count : 1024;
    if (fread(ibuf, 48, n, stdin) != n) return 0;
    for (size_t i = 0; i < n; i++) {
      uint16_t cw; memcpy(&cw, ibuf + 48 * i + 34, 2);
      uint8_t rec[48];
      memcpy(rec, ibuf + 48 * i, 48);
      memset(rec + 34, 0, 14);
      run3(e, rec, cw, obuf + 64 * i);
    }
    fwrite(obuf, 64, n, stdout);
    count -= n;
  }
  fflush(stdout);
  return 1;
}

/* exec <op3> <cw> <preset> <a> [<b>] */
static void exec3(const struct entry3 *e, char args[4][64], int nargs) {
  uint8_t cwv[16], pv[16], av[16], bv[16];
  memset(bv, 0, 16);
  if (nargs < 3 || nargs > 4 || !parse_hex(args[0], cwv) || !fits(cwv, 2) || !parse_hex(args[1], pv) ||
      !fits(pv, 2) || !parse_hex(args[2], av) || (nargs == 4 && !parse_hex(args[3], bv))) {
    printf("E bad-args %s\n", e->name); return;
  }
  uint8_t rec[48], o[64];
  memset(rec, 0, 48);
  memcpy(rec, av, 16); memcpy(rec + 16, bv, 16); memcpy(rec + 32, pv, 2);
  install3();
  run3(e, rec, (uint32_t)cwv[0] | ((uint32_t)cwv[1] << 8), o);
  if (o[47] & 0x80) { printf("E bad-args %s\n", e->name); return; }
  uint16_t sw, fsw, rf;
  memcpy(&sw, o + 42, 2); memcpy(&fsw, o + 44, 2); memcpy(&rf, o + 48, 2);
  printf("X ");
  print_hex(o, 10); printf(" "); print_hex(o + 16, 10); printf(" ");
  if (e->dw) print_hex(o + 32, e->dw); else printf("-");
  printf(" %x %x %x %x %x\n", sw, fsw, o[46], o[47], rf);
}

static void sweep(const struct entry *e, stub_t fn, uint32_t cw, uint64_t start, uint64_t count) {
  static unsigned char buf[16 * 4096];
  size_t k = 0;
  uint8_t in[16] __attribute__((aligned(16)));
  uint8_t out[16] __attribute__((aligned(16)));
  memset(in, 0, sizeof in);
  for (uint64_t i = 0; i < count; i++) {
    uint64_t a = start + i;
    memcpy(in, &a, 8);
    memset(out, 0x5a, sizeof out);
    uint16_t sw = 0;
    fn(in, out, cw, &sw);
    memset(buf + k, 0, 16);
    memcpy(buf + k, out, (size_t)e->out);
    memcpy(buf + k + 10, &sw, 2);
    k += 16;
    if (k == sizeof buf) { fwrite(buf, 1, k, stdout); k = 0; }
  }
  if (k) fwrite(buf, 1, k, stdout);
}

int main(void) {
  char line[512];
  char op[64], cws[64], as[64], ss[64], cs[64], xs[64];
  while (fgets(line, sizeof line, stdin)) {
    if (line[0] == '\n' || line[0] == '#') continue;
    int n = sscanf(line, "%63s %63s %63s %63s %63s %63s", op, cws, as, ss, cs, xs);
    if (n < 1) continue;
    if (strcmp(op, "cpu") == 0) { print_cpu(); fflush(stdout); continue; }
    if (strcmp(op, "header") == 0) { print_header(); fflush(stdout); continue; }
    if (strcmp(op, "ops") == 0) {
      printf("O");
      for (size_t i = 0; i < NTABLE; i++) printf(" %s", table[i].name);
      printf("\n"); fflush(stdout); continue;
    }
    if (strcmp(op, "bin2") == 0) {
      int late;
      uint8_t cwv[16], ct[16];
      const struct entry2 *e = n == 4 ? find2(cws, &late) : NULL;
      if (!e || !parse_hex(as, cwv) || !fits(cwv, 2) || !parse_hex(ss, ct) || !fits(ct, 8)) {
        printf("E bad-args bin2\n"); fflush(stdout); return 1;
      }
      uint32_t cw = (uint32_t)cwv[0] | ((uint32_t)cwv[1] << 8);
      if ((cw & 0x3f) != 0x3f) { printf("E unmasked %s\n", cws); fflush(stdout); return 1; }
      uint64_t count;
      memcpy(&count, ct, 8);
      if (!bin2(e, late, cw, count)) return 1;
      continue;
    }
    if (strcmp(op, "bin3") == 0) {
      uint8_t ct[16];
      const struct entry3 *e = n == 3 ? find3(cws) : NULL;
      if (!e || !parse_hex(as, ct) || !fits(ct, 8)) { printf("E bad-args bin3\n"); fflush(stdout); return 1; }
      uint64_t count;
      memcpy(&count, ct, 8);
      if (!bin3(e, count)) return 1;
      continue;
    }
    if (strcmp(op, "exec") == 0) {
      const struct entry3 *e = n >= 2 ? find3(cws) : NULL;
      if (!e) { printf("E unknown-op %s\n", n >= 2 ? cws : ""); fflush(stdout); continue; }
      char args[4][64];
      int nargs = n - 2;
      if (nargs > 0) strcpy(args[0], as);
      if (nargs > 1) strcpy(args[1], ss);
      if (nargs > 2) strcpy(args[2], cs);
      if (nargs > 3) strcpy(args[3], xs);
      exec3(e, args, nargs);
      fflush(stdout);
      continue;
    }
    if (strcmp(op, "ops3") == 0) {
      printf("O");
      for (size_t i = 0; i < NTABLE3; i++) printf(" %s", table3[i].name);
      printf("\n"); fflush(stdout); continue;
    }
    if (strcmp(op, "ops2") == 0) {
      printf("O");
      for (size_t i = 0; i < NTABLE2; i++) printf(" %s", table2[i].name);
      printf("\n"); fflush(stdout); continue;
    }
    {
      int late2;
      const struct entry2 *e2 = find2(op, &late2);
      if (e2) {
        char args[3][64];
        int nargs = n - 2 < 0 ? 0 : n - 2;
        if (nargs > 3 || n < 2) { printf("E bad-args %s\n", op); continue; }
        if (nargs > 0) strcpy(args[0], as);
        if (nargs > 1) strcpy(args[1], ss);
        if (nargs > 2) strcpy(args[2], cs);
        run2(e2, late2, op, cws, args, nargs);
        continue;
      }
    }
    if (strcmp(op, "sweep") == 0) {
      /* sweep <op> <cw> <start> <count>: shift the fields */
      int late;
      uint8_t cwv[16], st[16], ct[16];
      const struct entry *e = n == 5 ? find(cws, &late) : NULL;
      if (!e || e->in > 8 || e->out > 10 || !parse_hex(as, cwv) || !fits(cwv, 2) || !parse_hex(ss, st) ||
          !fits(st, 8) || !parse_hex(cs, ct) || !fits(ct, 8)) {
        printf("E bad-args sweep\n"); fflush(stdout); continue;
      }
      uint32_t cw = (uint32_t)cwv[0] | ((uint32_t)cwv[1] << 8);
      if ((cw & 0x3f) != 0x3f) { printf("E unmasked %s\n", cws); fflush(stdout); continue; }
      uint64_t start, count;
      memcpy(&start, st, 8); memcpy(&count, ct, 8);
      sweep(e, late ? e->late : e->fn, cw, start, count);
      fflush(stdout);
      continue;
    }
    int late;
    const struct entry *e = find(op, &late);
    if (!e) { printf("E unknown-op %s\n", op); continue; }
    uint8_t cwv[16];
    uint8_t in[16] __attribute__((aligned(16)));
    uint8_t out[16] __attribute__((aligned(16)));
    if (n != 3 || !parse_hex(cws, cwv) || !fits(cwv, 2) || !parse_hex(as, in) || !fits(in, e->in)) {
      printf("E bad-args %s\n", op);
      continue;
    }
    uint32_t cw = (uint32_t)cwv[0] | ((uint32_t)cwv[1] << 8);
    if ((cw & 0x3f) != 0x3f) { printf("E unmasked %s\n", op); continue; }
    memset(out, 0x5a, sizeof out);
    uint16_t sw = 0;
    (late ? e->late : e->fn)(in, out, cw, &sw);
    printf("R ");
    print_hex(out, e->out);
    printf(" %x\n", sw);
  }
  return 0;
}
