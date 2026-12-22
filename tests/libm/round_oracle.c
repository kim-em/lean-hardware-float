/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/*
 * The C library's rounding functions as a black box, for `libmround`
 * (tests/HardwareFloatTest/LibmRound.lean, tests/ORACLES.md): rint,
 * nearbyint, trunc, floor, ceil, round, roundeven, lrint and llrint (C11
 * 7.12.9; roundeven is C23 and IEEE 754-2019 roundToIntegralTiesToEven) at
 * float, double and long double.
 *
 * The first line written is `I ldbl=<LDBL_MANT_DIG>` (64: the x87
 * extended format, x86-64; 113: binary128, AArch64).  Then it reads lines
 * `F T M X` from stdin, where
 *   F is the function name above,
 *   T is the type: `f` float, `d` double, `l` long double,
 *   M is the rounding direction, set with fesetround before the call:
 *     `n` to nearest, `u` upward, `d` downward, `z` toward zero,
 *   X is the operand's bit pattern in hex: 8 digits for float, 16 for
 *     double, for long double 20 (x87: sign and exponent in the top 16
 *     bits, then the 64-bit significand with its integer bit) or 32
 *     (binary128).
 * and writes one line per query, `R <result-hex> <flags-hex>`: the result's
 * bit pattern at the operand's width (for lrint and llrint the 64-bit
 * two's complement integer, 16 digits), and the exceptions the call raised
 * in MXCSR bit order (invalid 1, divide-by-zero 4, overflow 8, underflow
 * 0x10, inexact 0x20), cleared before the call.  Malformed lines give
 * `E <message>`.  The functions are called through volatile pointers, so
 * the compiler neither folds nor inlines them.
 */
#define _GNU_SOURCE
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned flags_now(void) {
  unsigned r = 0;
  if (fetestexcept(FE_INVALID)) r |= 1;
  if (fetestexcept(FE_DIVBYZERO)) r |= 4;
  if (fetestexcept(FE_OVERFLOW)) r |= 8;
  if (fetestexcept(FE_UNDERFLOW)) r |= 0x10;
  if (fetestexcept(FE_INEXACT)) r |= 0x20;
  return r;
}

typedef float (*fn_f)(float);
typedef double (*fn_d)(double);
typedef long double (*fn_l)(long double);
typedef long (*lfn_f)(float);
typedef long (*lfn_d)(double);
typedef long (*lfn_l)(long double);
typedef long long (*llfn_f)(float);
typedef long long (*llfn_d)(double);
typedef long long (*llfn_l)(long double);

struct fns {
  const char *name;
  fn_f f; fn_d d; fn_l l;
};

static struct fns table[] = {
  {"rint", rintf, rint, rintl},
  {"nearbyint", nearbyintf, nearbyint, nearbyintl},
  {"trunc", truncf, trunc, truncl},
  {"floor", floorf, floor, floorl},
  {"ceil", ceilf, ceil, ceill},
  {"round", roundf, round, roundl},
  {"roundeven", roundevenf, roundeven, roundevenl},
};

static volatile lfn_f lrintf_p = lrintf;
static volatile lfn_d lrint_p = lrint;
static volatile lfn_l lrintl_p = lrintl;
static volatile llfn_f llrintf_p = llrintf;
static volatile llfn_d llrint_p = llrint;
static volatile llfn_l llrintl_p = llrintl;

/* Parse `digits` hex digits of s into the bytes of out, least significant
 * byte first. */
static int parse_hex(const char *s, size_t digits, unsigned char *out) {
  if (strlen(s) != digits) return 0;
  for (size_t i = 0; i < digits; i++) {
    char c = s[digits - 1 - i];
    int v;
    if (c >= '0' && c <= '9') v = c - '0';
    else if (c >= 'a' && c <= 'f') v = c - 'a' + 10;
    else if (c >= 'A' && c <= 'F') v = c - 'A' + 10;
    else return 0;
    if (i % 2 == 0) out[i / 2] = (unsigned char)v;
    else out[i / 2] |= (unsigned char)(v << 4);
  }
  return 1;
}

static void print_hex(const unsigned char *b, size_t digits) {
  char buf[40];
  for (size_t i = 0; i < digits; i++) {
    unsigned v = (i % 2 == 0) ? (b[i / 2] & 15) : (b[i / 2] >> 4);
    buf[digits - 1 - i] = "0123456789abcdef"[v];
  }
  buf[digits] = 0;
  fputs(buf, stdout);
}

int main(void) {
  int ldbl = LDBL_MANT_DIG;
  size_t ldigits = ldbl == 64 ? 20 : ldbl == 113 ? 32 : 0;
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  printf("I ldbl=%d\n", ldbl);
  char *line = NULL;
  size_t cap = 0;
  ssize_t n;
  while ((n = getline(&line, &cap, stdin)) >= 0) {
    if (n > 0 && line[n - 1] == '\n') line[--n] = 0;
    char fname[16], ty[4], m[4], x[40];
    if (sscanf(line, "%15s %3s %3s %39s", fname, ty, m, x) != 4) { printf("E malformed\n"); continue; }
    int mode;
    switch (m[0]) {
      case 'n': mode = FE_TONEAREST; break;
      case 'u': mode = FE_UPWARD; break;
      case 'd': mode = FE_DOWNWARD; break;
      case 'z': mode = FE_TOWARDZERO; break;
      default: printf("E mode\n"); continue;
    }
    int isl = !strcmp(fname, "lrint"), isll = !strcmp(fname, "llrint");
    struct fns *fn = NULL;
    for (size_t i = 0; i < sizeof table / sizeof table[0]; i++)
      if (!strcmp(fname, table[i].name)) fn = &table[i];
    if (!fn && !isl && !isll) { printf("E function\n"); continue; }
    size_t digits = ty[0] == 'f' ? 8 : ty[0] == 'd' ? 16 : ty[0] == 'l' ? ldigits : 0;
    unsigned char in[16] = {0}, out[16] = {0};
    if (!digits || ty[1] || !parse_hex(x, digits, in)) { printf("E operand\n"); continue; }
    size_t odigits = (isl || isll) ? 16 : digits;
    unsigned fl = 0;
    fesetround(mode);
    feclearexcept(FE_ALL_EXCEPT);
    if (ty[0] == 'f') {
      volatile float a; memcpy((void *)&a, in, 4);
      if (isl || isll) { long long r = isl ? lrintf_p(a) : llrintf_p(a); fl = flags_now(); memcpy(out, &r, 8); }
      else { volatile fn_f p = fn->f; volatile float r = p(a); fl = flags_now(); memcpy(out, (void *)&r, 4); }
    } else if (ty[0] == 'd') {
      volatile double a; memcpy((void *)&a, in, 8);
      if (isl || isll) { long long r = isl ? lrint_p(a) : llrint_p(a); fl = flags_now(); memcpy(out, &r, 8); }
      else { volatile fn_d p = fn->d; volatile double r = p(a); fl = flags_now(); memcpy(out, (void *)&r, 8); }
    } else {
      volatile long double a; memset((void *)&a, 0, sizeof a); memcpy((void *)&a, in, digits / 2);
      if (isl || isll) { long long r = isl ? lrintl_p(a) : llrintl_p(a); fl = flags_now(); memcpy(out, &r, 8); }
      else {
        volatile fn_l p = fn->l; volatile long double r = p(a); fl = flags_now();
        memcpy(out, (void *)&r, digits / 2);
      }
    }
    fesetround(FE_TONEAREST);
    printf("R ");
    print_hex(out, odigits);
    printf(" %02x\n", fl);
  }
  free(line);
  return 0;
}
