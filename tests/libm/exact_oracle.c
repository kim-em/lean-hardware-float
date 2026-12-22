/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/* Oracle for the exactly specified functions of <math.h> (tests/ORACLES.md):
 * fmod, remainder, remquo, frexp, ldexp, scalbn, scalbln, ilogb, logb,
 * nextafter, nexttoward and fdim (C11 7.12.6, 7.12.10 to 7.12.12, Annex F.10),
 * at float, double and long double, from the host's C library, called as a
 * black box.  Each case runs in the rounding mode set with fesetround, and
 * the exceptions are read back with fetestexcept.  It is independent of the
 * Lean library.
 *
 * Reads lines "<fn> <ty> <rm> <x> <y>", where <fn> is one of the twelve
 * names above (without the f or l suffix), <ty> is f, d or l, <rm> is one of
 * rne rdn rup rtz, <x> is the encoding of x in hexadecimal, and <y> is the
 * encoding of y in hexadecimal (fmod, remainder, remquo, nextafter, fdim; a
 * long double for nexttoward), a decimal integer (ldexp, scalbn: int;
 * scalbln: long), or "-" (frexp, ilogb, logb).  A long double is written as
 * 20 hexadecimal digits on x86-64 (the 80-bit x87 encoding, sign and exponent
 * first) and as 32 on AArch64 (binary128).  Writes one line per input:
 *   "R <bits> <flags> <n>"
 * with <bits> the result's encoding (0 for ilogb), <flags> the raised
 * exceptions as a bit set (1 invalid, 4 divide-by-zero, 8 overflow,
 * 16 underflow, 32 inexact), and <n> the integer result: the quotient bits
 * of remquo, the exponent of frexp, the value of ilogb, 0 otherwise.
 *
 * The line "info" prints the implementation's choices C leaves open:
 *   "I ldbl_mant_dig=<p> fp_ilogb0=<v> fp_ilogbnan=<v> remquo_q=<q>
 *    frexp_inf_e=<e> frexp_nan_e=<e>"
 * with remquo_q the quotient stored by remquo(1023, 1) (C11 7.12.10.3
 * requires at least its low three bits).
 */
#include <fenv.h>
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if LDBL_MANT_DIG == 64
#define LD_DIGITS 20
#elif LDBL_MANT_DIG == 113
#define LD_DIGITS 32
#else
#error "long double must be the x87 80-bit format or binary128"
#endif

static unsigned flags_now(void) {
  unsigned r = 0;
  if (fetestexcept(FE_INVALID)) r |= 1;
  if (fetestexcept(FE_DIVBYZERO)) r |= 4;
  if (fetestexcept(FE_OVERFLOW)) r |= 8;
  if (fetestexcept(FE_UNDERFLOW)) r |= 16;
  if (fetestexcept(FE_INEXACT)) r |= 32;
  return r;
}

static int mode_of(const char *rm) {
  if (strcmp(rm, "rne") == 0) return FE_TONEAREST;
  if (strcmp(rm, "rdn") == 0) return FE_DOWNWARD;
  if (strcmp(rm, "rup") == 0) return FE_UPWARD;
  if (strcmp(rm, "rtz") == 0) return FE_TOWARDZERO;
  return -1;
}

/* A 128-bit encoding read from and written as hexadecimal digits. */
typedef unsigned __int128 u128;

static int parse_hex(const char *s, u128 *out) {
  u128 v = 0;
  if (!*s) return 0;
  for (; *s; s++) {
    int d;
    if (*s >= '0' && *s <= '9') d = *s - '0';
    else if (*s >= 'a' && *s <= 'f') d = *s - 'a' + 10;
    else if (*s >= 'A' && *s <= 'F') d = *s - 'A' + 10;
    else return 0;
    v = (v << 4) | (u128)d;
  }
  *out = v;
  return 1;
}

static void print_hex(u128 v) {
  char buf[40];
  int n = 0;
  do { buf[n++] = "0123456789abcdef"[(unsigned)(v & 15)]; v >>= 4; } while (v);
  while (n) putchar(buf[--n]);
}

static float f_of(u128 v) { uint32_t b = (uint32_t)v; float x; memcpy(&x, &b, 4); return x; }
static double d_of(u128 v) { uint64_t b = (uint64_t)v; double x; memcpy(&x, &b, 8); return x; }
static u128 of_f(float x) { uint32_t b; memcpy(&b, &x, 4); return b; }
static u128 of_d(double x) { uint64_t b; memcpy(&b, &x, 8); return b; }

/* The bytes of a long double are little-endian on both targets; on x86-64
 * only the low ten of its sixteen bytes are the value. */
static long double l_of(u128 v) {
  long double x;
  memset(&x, 0, sizeof x);
  unsigned char b[16];
  for (int i = 0; i < 16; i++) b[i] = (unsigned char)(v >> (8 * i));
  memcpy(&x, b, LD_DIGITS / 2);
  return x;
}
static u128 of_l(long double x) {
  unsigned char b[16];
  memset(b, 0, sizeof b);
  memcpy(b, &x, LD_DIGITS / 2);
  u128 v = 0;
  for (int i = LD_DIGITS / 2 - 1; i >= 0; i--) v = (v << 8) | b[i];
  return v;
}

/* The arguments live in volatile objects and the calls are out of line, so
 * that each call runs at run time in the mode just set. */
static volatile float vf1, vf2;
static volatile double vd1, vd2;
static volatile long double vl1, vl2;
static volatile int vi;
static volatile long vlong;

struct res { u128 bits; long long n; };

__attribute__((noinline)) static int run_f(const char *fn, struct res *r) {
  int e = 0;
  float x = vf1, y = vf2;
  if (!strcmp(fn, "fmod")) r->bits = of_f(fmodf(x, y));
  else if (!strcmp(fn, "remainder")) r->bits = of_f(remainderf(x, y));
  else if (!strcmp(fn, "remquo")) { r->bits = of_f(remquof(x, y, &e)); r->n = e; }
  else if (!strcmp(fn, "frexp")) { r->bits = of_f(frexpf(x, &e)); r->n = e; }
  else if (!strcmp(fn, "ldexp")) r->bits = of_f(ldexpf(x, vi));
  else if (!strcmp(fn, "scalbn")) r->bits = of_f(scalbnf(x, vi));
  else if (!strcmp(fn, "scalbln")) r->bits = of_f(scalblnf(x, vlong));
  else if (!strcmp(fn, "ilogb")) { r->bits = 0; r->n = ilogbf(x); }
  else if (!strcmp(fn, "logb")) r->bits = of_f(logbf(x));
  else if (!strcmp(fn, "nextafter")) r->bits = of_f(nextafterf(x, y));
  else if (!strcmp(fn, "nexttoward")) r->bits = of_f(nexttowardf(x, vl2));
  else if (!strcmp(fn, "fdim")) r->bits = of_f(fdimf(x, y));
  else return 0;
  return 1;
}

__attribute__((noinline)) static int run_d(const char *fn, struct res *r) {
  int e = 0;
  double x = vd1, y = vd2;
  if (!strcmp(fn, "fmod")) r->bits = of_d(fmod(x, y));
  else if (!strcmp(fn, "remainder")) r->bits = of_d(remainder(x, y));
  else if (!strcmp(fn, "remquo")) { r->bits = of_d(remquo(x, y, &e)); r->n = e; }
  else if (!strcmp(fn, "frexp")) { r->bits = of_d(frexp(x, &e)); r->n = e; }
  else if (!strcmp(fn, "ldexp")) r->bits = of_d(ldexp(x, vi));
  else if (!strcmp(fn, "scalbn")) r->bits = of_d(scalbn(x, vi));
  else if (!strcmp(fn, "scalbln")) r->bits = of_d(scalbln(x, vlong));
  else if (!strcmp(fn, "ilogb")) { r->bits = 0; r->n = ilogb(x); }
  else if (!strcmp(fn, "logb")) r->bits = of_d(logb(x));
  else if (!strcmp(fn, "nextafter")) r->bits = of_d(nextafter(x, y));
  else if (!strcmp(fn, "nexttoward")) r->bits = of_d(nexttoward(x, vl2));
  else if (!strcmp(fn, "fdim")) r->bits = of_d(fdim(x, y));
  else return 0;
  return 1;
}

__attribute__((noinline)) static int run_l(const char *fn, struct res *r) {
  int e = 0;
  long double x = vl1, y = vl2;
  if (!strcmp(fn, "fmod")) r->bits = of_l(fmodl(x, y));
  else if (!strcmp(fn, "remainder")) r->bits = of_l(remainderl(x, y));
  else if (!strcmp(fn, "remquo")) { r->bits = of_l(remquol(x, y, &e)); r->n = e; }
  else if (!strcmp(fn, "frexp")) { r->bits = of_l(frexpl(x, &e)); r->n = e; }
  else if (!strcmp(fn, "ldexp")) r->bits = of_l(ldexpl(x, vi));
  else if (!strcmp(fn, "scalbn")) r->bits = of_l(scalbnl(x, vi));
  else if (!strcmp(fn, "scalbln")) r->bits = of_l(scalblnl(x, vlong));
  else if (!strcmp(fn, "ilogb")) { r->bits = 0; r->n = ilogbl(x); }
  else if (!strcmp(fn, "logb")) r->bits = of_l(logbl(x));
  else if (!strcmp(fn, "nextafter")) r->bits = of_l(nextafterl(x, y));
  else if (!strcmp(fn, "nexttoward")) r->bits = of_l(nexttowardl(x, y));
  else if (!strcmp(fn, "fdim")) r->bits = of_l(fdiml(x, y));
  else return 0;
  return 1;
}

static void info(void) {
  int q = 0, ei = 0, en = 0;
  volatile double a = 1023.0, b = 1.0, inf = INFINITY, nan = NAN;
  (void)remquo(a, b, &q);
  (void)frexp(inf, &ei);
  (void)frexp(nan, &en);
  printf("I ldbl_mant_dig=%d fp_ilogb0=%d fp_ilogbnan=%d remquo_q=%d frexp_inf_e=%d frexp_nan_e=%d\n",
         LDBL_MANT_DIG, FP_ILOGB0, FP_ILOGBNAN, q, ei, en);
}

static int is_int_arg(const char *fn) {
  return !strcmp(fn, "ldexp") || !strcmp(fn, "scalbn") || !strcmp(fn, "scalbln");
}

int main(void) {
  char line[256], fn[32], ty[8], rm[8], xs[64], ys[64];
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  while (fgets(line, sizeof line, stdin)) {
    if (line[0] == '\n' || line[0] == '#') continue;
    if (!strncmp(line, "info", 4)) { info(); continue; }
    if (sscanf(line, "%31s %7s %7s %63s %63s", fn, ty, rm, xs, ys) != 5) { printf("E bad-args\n"); continue; }
    int m = mode_of(rm);
    u128 x, y = 0;
    long long n = 0;
    if (m < 0 || !parse_hex(xs, &x)) { printf("E bad-operand\n"); continue; }
    if (is_int_arg(fn)) {
      char *end;
      n = strtoll(ys, &end, 10);
      if (*end) { printf("E bad-integer\n"); continue; }
    } else if (strcmp(ys, "-") && !parse_hex(ys, &y)) { printf("E bad-operand\n"); continue; }
    vi = (int)n;
    vlong = (long)n;
    int lty = !strcmp(fn, "nexttoward");
    struct res r = { 0, 0 };
    int ok;
    if (!strcmp(ty, "f")) {
      vf1 = f_of(x); vf2 = f_of(y); if (lty) vl2 = l_of(y);
      fesetround(m); feclearexcept(FE_ALL_EXCEPT);
      ok = run_f(fn, &r);
    } else if (!strcmp(ty, "d")) {
      vd1 = d_of(x); vd2 = d_of(y); if (lty) vl2 = l_of(y);
      fesetround(m); feclearexcept(FE_ALL_EXCEPT);
      ok = run_d(fn, &r);
    } else if (!strcmp(ty, "l")) {
      vl1 = l_of(x); vl2 = l_of(y);
      fesetround(m); feclearexcept(FE_ALL_EXCEPT);
      ok = run_l(fn, &r);
    } else { printf("E bad-type\n"); continue; }
    unsigned fl = flags_now();
    fesetround(FE_TONEAREST);
    if (!ok) { printf("E unknown-function\n"); continue; }
    printf("R ");
    print_hex(r.bits);
    printf(" %x %lld\n", fl, r.n);
  }
  return 0;
}
