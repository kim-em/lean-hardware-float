/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/* The binary128 oracle (PLAN.md, milestone 21; tests/ORACLES.md).
 *
 * No A64 instruction operates on binary128.  On AArch64 Linux, C's `long
 * double` is binary128 and compiled code calls the runtime's soft-float
 * routines (__addtf3, __multf3, __lttf2, __extenddftf2, __fixtfdi, ...) and
 * libm's sqrtl and fmal.  This driver runs exactly those: each operation is
 * one C expression on `long double` operands, compiled out of line with
 * volatile operands so that it is evaluated at run time in the rounding
 * mode just set.  The routines are black boxes: they are only run on
 * inputs, never read.
 *
 * On x86-64 the same driver runs on `__float128` (the same IEEE binary128
 * operations, libgcc's routines and glibc's sqrtf128/fmaf128), an extra
 * check of non-NaN result bits only (tests/ORACLES.md); there `long
 * double` is the x87 format.  binary16 conversions need `_Float16`, which
 * this compiler may lack on x86-64; those ops then reply `U no-f16`.
 *
 * Protocol: one command per line on stdin, one reply per line on stdout.
 *
 *   <op> <rm> <a> <b> <c> [<fpcr>]
 *
 * <rm> is one of rne rdn rup rtz, set with fesetround.  <a> <b> <c> are
 * hexadecimal operands without 0x (1 to 32 digits): binary128 encodings
 * for the binary128 operands, the source encoding or integer (two's
 * complement at its width) for the conversions to binary128.  Unused
 * operands must still be given (write 0).  <fpcr> (AArch64 only, default 0)
 * may set FPCR.FZ (bit 24) and FPCR.DN (bit 25) on top of the rounding
 * mode, to check that the routines ignore them.  The flags are cleared
 * (feclearexcept, and on AArch64 FPSR := 0) before the operation and read
 * right after it.
 *
 * Replies:
 *   R <result> <flags>    the result in hexadecimal (32 digits for a
 *                         binary128 result, the destination width otherwise;
 *                         a comparison gives 0 or 1), and the flags raised:
 *                         1 invalid, 2 input denormal (A64 FPSR.IDC; never
 *                         on x86), 4 divide-by-zero, 8 overflow,
 *                         16 underflow, 32 inexact
 *   U <reason> <op>       not available on this machine (no-f16)
 *   E <reason> ...        malformed command
 *
 * Ops (a, b, c binary128 unless stated; results binary128 unless stated):
 *   add sub mul div      a + b, a - b, a * b, a / b
 *   sqrt                 sqrtl(a) (x86: sqrtf128)
 *   fma                  fmal(a, b, c) = a * b + c (x86: fmaf128)
 *   eq ne lt le gt ge    a == b ... a >= b, result 0 or 1
 *   isless islessequal isgreater isgreaterequal islessgreater
 *                        the quiet C99 comparison macros
 *   unord                __builtin_isunordered(a, b)
 *   tof16 tof32 tof64    (_Float16) a, (float) a, (double) a
 *   fromf16 fromf32 fromf64
 *                        (long double) of the a-encoded narrower value
 *   toi32 toi64 toi128 tou32 tou64 tou128
 *                        (int32_t) a ... (unsigned __int128) a: C's
 *                        truncating conversion; results at the width
 *   fromi32 fromi64 fromi128 fromu32 fromu64 fromu128
 *                        (long double) of the integer a
 *
 * Other commands: `info` prints the configuration (LDBL_MANT_DIG, sizeof,
 * the routines' type) on one line `I ...`.
 *
 * At startup the driver checks that the binary128 type has 113 bits of
 * precision and 16 bytes, and runs known answers that follow from IEEE
 * 754-2019 alone (directed rounding and the inexact, overflow and
 * divide-by-zero flags); it exits with status 4 if the runtime fails them,
 * so that a runtime that ignores the rounding mode or the flags is an
 * oracle error, never a library mismatch.
 */
#define _GNU_SOURCE
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef __int128 s128;

#if defined(__aarch64__)
typedef long double F128;
#define F128_MANT_DIG LDBL_MANT_DIG
#define SQRT128 sqrtl
#define FMA128 fmal
#define HAVE_F16 1
#define TYPE_NAME "long double (AArch64)"
#elif defined(__x86_64__)
typedef __float128 F128;
#define F128_MANT_DIG 113
#define SQRT128 sqrtf128
#define FMA128 fmaf128
#if defined(__FLT16_MANT_DIG__)
#define HAVE_F16 1
#else
#define HAVE_F16 0
#endif
#define TYPE_NAME "__float128 (x86-64)"
#else
#error "f128_oracle: AArch64 or x86-64 only"
#endif

_Static_assert(sizeof(F128) == 16, "binary128 is 16 bytes");

static F128 of_bits(u128 x) { F128 r; memcpy(&r, &x, 16); return r; }
static u128 bits_of(F128 r) { u128 x; memcpy(&x, &r, 16); return x; }

#if defined(__aarch64__)
static uint64_t get_fpcr(void) { uint64_t v; __asm__ volatile("mrs %0, fpcr" : "=r"(v)); return v; }
static void set_fpcr(uint64_t v) { __asm__ volatile("msr fpcr, %0" : : "r"(v)); }
static uint64_t get_fpsr(void) { uint64_t v; __asm__ volatile("mrs %0, fpsr" : "=r"(v)); return v; }
static void set_fpsr(uint64_t v) { __asm__ volatile("msr fpsr, %0" : : "r"(v)); }
#endif

static void clear_flags(void) {
  feclearexcept(FE_ALL_EXCEPT);
#if defined(__aarch64__)
  set_fpsr(0);
#endif
}

static unsigned flags_now(void) {
  unsigned r = 0;
  if (fetestexcept(FE_INVALID)) r |= 1;
  if (fetestexcept(FE_DIVBYZERO)) r |= 4;
  if (fetestexcept(FE_OVERFLOW)) r |= 8;
  if (fetestexcept(FE_UNDERFLOW)) r |= 16;
  if (fetestexcept(FE_INEXACT)) r |= 32;
#if defined(__aarch64__)
  uint64_t s = get_fpsr();
  if (s & (1u << 7)) r |= 2;   /* IDC */
  /* fetestexcept reads FPSR too; cross-check the five IEEE flags */
  unsigned raw = 0;
  if (s & 1) raw |= 1;
  if (s & 2) raw |= 4;
  if (s & 4) raw |= 8;
  if (s & 8) raw |= 16;
  if (s & 16) raw |= 32;
  if (raw != (r & ~2u)) r |= 0x100;  /* never expected: reported as a flag bit */
#endif
  return r;
}

/* The result of one operation: up to 128 bits and the result width. */
struct res { u128 v; int width; };

static struct res f(F128 x) { struct res r = { bits_of(x), 128 }; return r; }
static struct res b(int x) { struct res r = { (u128)(x != 0), 1 }; return r; }
static struct res w(u128 x, int width) { struct res r = { x, width }; return r; }

/* The runtime's binary128-to-integer routines (the libgcc soft-float ABI
   names; `TF` is binary128 on both targets), called by name. */
extern int __fixtfsi(F128);
extern long long __fixtfdi(F128);
extern s128 __fixtfti(F128);
extern unsigned int __fixunstfsi(F128);
extern unsigned long long __fixunstfdi(F128);
extern u128 __fixunstfti(F128);

enum { OK = 0, UNKNOWN = 1, NOF16 = 2 };

/* Out of line, with volatile operands. */
__attribute__((noinline)) static int run(const char *op, u128 ua, u128 ub, u128 uc, struct res *out) {
  volatile F128 a = of_bits(ua), bb = of_bits(ub), c = of_bits(uc);
  volatile F128 r;
#define BIN(name, expr) if (strcmp(op, name) == 0) { r = (expr); *out = f(r); return OK; }
#define CMP(name, expr) if (strcmp(op, name) == 0) { volatile int t = (expr); *out = b(t); return OK; }
  BIN("add", a + bb)
  BIN("sub", a - bb)
  BIN("mul", a * bb)
  BIN("div", a / bb)
  BIN("sqrt", SQRT128(a))
  BIN("fma", FMA128(a, bb, c))
  CMP("eq", a == bb)
  CMP("ne", a != bb)
  CMP("lt", a < bb)
  CMP("le", a <= bb)
  CMP("gt", a > bb)
  CMP("ge", a >= bb)
  CMP("isless", __builtin_isless(a, bb))
  CMP("islessequal", __builtin_islessequal(a, bb))
  CMP("isgreater", __builtin_isgreater(a, bb))
  CMP("isgreaterequal", __builtin_isgreaterequal(a, bb))
  CMP("islessgreater", __builtin_islessgreater(a, bb))
  CMP("unord", __builtin_isunordered(a, bb))
  if (strcmp(op, "tof32") == 0) { volatile float t = (float)a; uint32_t x; memcpy(&x, (const void *)&t, 4); *out = w(x, 32); return OK; }
  if (strcmp(op, "tof64") == 0) { volatile double t = (double)a; uint64_t x; memcpy(&x, (const void *)&t, 8); *out = w(x, 64); return OK; }
  if (strcmp(op, "fromf32") == 0) { uint32_t x = (uint32_t)ua; float t; memcpy(&t, &x, 4); volatile float vt = t; r = (F128)vt; *out = f(r); return OK; }
  if (strcmp(op, "fromf64") == 0) { uint64_t x = (uint64_t)ua; double t; memcpy(&t, &x, 8); volatile double vt = t; r = (F128)vt; *out = f(r); return OK; }
#if HAVE_F16
  if (strcmp(op, "tof16") == 0) { volatile _Float16 t = (_Float16)a; uint16_t x; memcpy(&x, (const void *)&t, 2); *out = w(x, 16); return OK; }
  if (strcmp(op, "fromf16") == 0) { uint16_t x = (uint16_t)ua; _Float16 t; memcpy(&t, &x, 2); volatile _Float16 vt = t; r = (F128)vt; *out = f(r); return OK; }
#else
  if (strcmp(op, "tof16") == 0 || strcmp(op, "fromf16") == 0) return NOF16;
#endif
  /* The conversions to integers call the runtime's entry points directly,
     not C casts: a cast of a NaN, an infinity or an out-of-range value is
     undefined in C (6.3.1.4), so the compiler need not lower it to the
     routine (and may trap, e.g. with -fsanitize=float-cast-overflow).  The
     routine is what C programs on this target call for an in-range cast. */
  if (strcmp(op, "toi32") == 0) { volatile int32_t t = (int32_t)__fixtfsi(a); *out = w((uint32_t)t, 32); return OK; }
  if (strcmp(op, "toi64") == 0) { volatile int64_t t = (int64_t)__fixtfdi(a); *out = w((uint64_t)t, 64); return OK; }
  if (strcmp(op, "toi128") == 0) { volatile s128 t = __fixtfti(a); *out = w((u128)t, 128); return OK; }
  if (strcmp(op, "tou32") == 0) { volatile uint32_t t = (uint32_t)__fixunstfsi(a); *out = w(t, 32); return OK; }
  if (strcmp(op, "tou64") == 0) { volatile uint64_t t = (uint64_t)__fixunstfdi(a); *out = w(t, 64); return OK; }
  if (strcmp(op, "tou128") == 0) { volatile u128 t = __fixunstfti(a); *out = w(t, 128); return OK; }
  if (strcmp(op, "fromi32") == 0) { volatile int32_t t = (int32_t)(uint32_t)ua; r = (F128)t; *out = f(r); return OK; }
  if (strcmp(op, "fromi64") == 0) { volatile int64_t t = (int64_t)(uint64_t)ua; r = (F128)t; *out = f(r); return OK; }
  if (strcmp(op, "fromi128") == 0) { volatile s128 t = (s128)ua; r = (F128)t; *out = f(r); return OK; }
  if (strcmp(op, "fromu32") == 0) { volatile uint32_t t = (uint32_t)ua; r = (F128)t; *out = f(r); return OK; }
  if (strcmp(op, "fromu64") == 0) { volatile uint64_t t = (uint64_t)ua; r = (F128)t; *out = f(r); return OK; }
  if (strcmp(op, "fromu128") == 0) { volatile u128 t = ua; r = (F128)t; *out = f(r); return OK; }
  (void)c;
  return UNKNOWN;
#undef BIN
#undef CMP
}

static int mode_of(const char *rm) {
  if (strcmp(rm, "rne") == 0) return FE_TONEAREST;
  if (strcmp(rm, "rdn") == 0) return FE_DOWNWARD;
  if (strcmp(rm, "rup") == 0) return FE_UPWARD;
  if (strcmp(rm, "rtz") == 0) return FE_TOWARDZERO;
  return -1;
}

/* A complete hexadecimal token of 1 to 32 digits. */
static int parse_hex(const char *s, u128 *out) {
  size_t n = strlen(s);
  if (n == 0 || n > 32) return 0;
  u128 v = 0;
  for (size_t i = 0; i < n; i++) {
    char ch = s[i];
    unsigned d;
    if (ch >= '0' && ch <= '9') d = (unsigned)(ch - '0');
    else if (ch >= 'a' && ch <= 'f') d = (unsigned)(ch - 'a' + 10);
    else if (ch >= 'A' && ch <= 'F') d = (unsigned)(ch - 'A' + 10);
    else return 0;
    v = (v << 4) | d;
  }
  *out = v;
  return 1;
}

static void print_hex(u128 v, int width) {
  int digits = width <= 1 ? 1 : (width + 3) / 4;
  char buf[40];
  for (int i = digits - 1; i >= 0; i--) {
    unsigned d = (unsigned)(v & 0xF);
    buf[i] = (char)(d < 10 ? '0' + d : 'a' + d - 10);
    v >>= 4;
  }
  buf[digits] = 0;
  fputs(buf, stdout);
}

/* One operation in a mode (and, on AArch64, extra FPCR bits). */
static int do_op(const char *op, int mode, uint64_t fpcr, u128 a, u128 bb, u128 c, struct res *r,
                 unsigned *fl) {
  fesetround(mode);
#if defined(__aarch64__)
  uint64_t saved = get_fpcr();
  if (fpcr) set_fpcr(saved | fpcr);
#else
  (void)fpcr;
#endif
  clear_flags();
  int st = run(op, a, bb, c, r);
  *fl = flags_now();
#if defined(__aarch64__)
  if (fpcr) set_fpcr(saved);
#endif
  fesetround(FE_TONEAREST);
  return st;
}

#define ONE   ((u128)0x3FFF << 112)                 /* 1.0 */
#define EPS   (((u128)0x3FFF << 112) | 1)           /* 1 + 2^-112 */
#define MAXF  ((((u128)0x7FFE << 112)) | ((((u128)1) << 112) - 1)) /* largest finite */
#define INF   ((u128)0x7FFF << 112)
#define ZERO  ((u128)0)
#define THIRD_HI 0x3FFD555555555555ull

struct known { const char *op; int mode; u128 a, b; u128 r; unsigned fl; };

static int self_check(void) {
  if (F128_MANT_DIG != 113) {
    fprintf(stderr, "f128-oracle: the binary128 type has %d bits of precision, not 113\n", F128_MANT_DIG);
    return 0;
  }
  const u128 three = ((u128)0x4000 << 112) | ((u128)1 << 111);     /* 3.0 */
  const u128 third_dn = ((u128)THIRD_HI << 64) | 0x5555555555555555ull; /* 1/3 rounded down */
  const struct known k[] = {
    /* 1 + (1 + 2^-112) = 2 + 2^-112, a tie in [2, 4), to even: 2, inexact */
    { "add", FE_TONEAREST, ONE, EPS, ((u128)0x4000 << 112), 32 },
    /* 1/3 toward zero and up, inexact */
    { "div", FE_TOWARDZERO, ONE, three, third_dn, 32 },
    { "div", FE_UPWARD, ONE, three, third_dn + 1, 32 },
    /* the largest finite doubled: +inf with overflow and inexact in nearest,
       the largest finite toward zero */
    { "add", FE_TONEAREST, MAXF, MAXF, INF, 8 | 32 },
    { "add", FE_TOWARDZERO, MAXF, MAXF, MAXF, 8 | 32 },
    /* 1/0: +inf with divide-by-zero only */
    { "div", FE_TONEAREST, ONE, ZERO, INF, 4 },
  };
  int ok = 1;
  for (unsigned i = 0; i < sizeof k / sizeof k[0]; i++) {
    struct res r; unsigned fl;
    do_op(k[i].op, k[i].mode, 0, k[i].a, k[i].b, 0, &r, &fl);
    if (r.v != k[i].r || fl != k[i].fl) {
      fprintf(stderr, "f128-oracle: runtime self-check %u (%s) failed: got %016llx%016llx %x, expected "
              "%016llx%016llx %x; the runtime ignores the rounding mode or the flags\n", i, k[i].op,
              (unsigned long long)(r.v >> 64), (unsigned long long)r.v, fl,
              (unsigned long long)(k[i].r >> 64), (unsigned long long)k[i].r, k[i].fl);
      ok = 0;
    }
  }
  return ok;
}

int main(void) {
  if (!self_check()) return 4;
  char line[512];
  while (fgets(line, sizeof line, stdin)) {
    if (line[0] == '\n' || line[0] == '#') continue;
    size_t n = strlen(line);
    if (n > 0 && line[n - 1] != '\n' && !feof(stdin)) {
      int ch;
      while ((ch = getchar()) != EOF && ch != '\n') {}
      printf("E bad-args\n"); fflush(stdout); continue;
    }
    char op[32], rm[8], sa[40], sb[40], sc[40], sf[40], extra[8];
    int k = sscanf(line, "%31s %7s %39s %39s %39s %39s %7s", op, rm, sa, sb, sc, sf, extra);
    if (k == 1 && strcmp(op, "info") == 0) {
      printf("I type=%s mant=%d size=%zu f16=%d\n", TYPE_NAME, F128_MANT_DIG, sizeof(F128), HAVE_F16);
      fflush(stdout); continue;
    }
    u128 a, bb, c, fp = 0;
    if ((k != 5 && k != 6) || !parse_hex(sa, &a) || !parse_hex(sb, &bb) || !parse_hex(sc, &c) ||
        (k == 6 && !parse_hex(sf, &fp))) {
      printf("E bad-args\n"); fflush(stdout); continue;
    }
    int mode = mode_of(rm);
    if (mode < 0) { printf("E bad-mode %s\n", rm); fflush(stdout); continue; }
#if defined(__aarch64__)
    if (fp & ~(u128)((1u << 24) | (1u << 25))) { printf("E bad-fpcr\n"); fflush(stdout); continue; }
#else
    if (fp != 0) { printf("E bad-fpcr\n"); fflush(stdout); continue; }
#endif
    struct res r; unsigned fl;
    int st = do_op(op, mode, (uint64_t)fp, a, bb, c, &r, &fl);
    if (st == UNKNOWN) { printf("E unknown-op %s\n", op); fflush(stdout); continue; }
    if (st == NOF16) { printf("U no-f16 %s\n", op); fflush(stdout); continue; }
    fputs("R ", stdout);
    print_hex(r.v, r.width);
    printf(" %x\n", fl);
    fflush(stdout);
  }
  return 0;
}
