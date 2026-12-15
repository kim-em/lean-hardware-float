/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/* Oracle for the 128-bit integer to float conversions (tests/ORACLES.md).
 *
 * x86-64 has no instruction that converts a 128-bit integer, so this oracle
 * is the C compiler's own conversion of `__int128` and `unsigned __int128`
 * to `float` and `double` (with GCC and Clang on x86-64 Linux, a call to the
 * runtime's __floattisf, __floatuntisf, __floattidf, __floatuntidf), in the
 * rounding mode set with fesetround, with the exception flags read back
 * with fetestexcept.  It is independent of the Lean library.
 *
 * Reads lines "<op> <rm> <hi> <lo>" (hexadecimal 64-bit halves of the
 * operand, without a 0x prefix), where <op> is one of
 *   s2s  (float) (__int128)            u2s  (float) (unsigned __int128)
 *   s2d  (double) (__int128)           u2d  (double) (unsigned __int128)
 * and <rm> one of rne rdn rup rtz.  Writes one line per input:
 *   "R <bits> <flags>"
 * with <bits> the result's encoding in hexadecimal and <flags> the raised
 * exceptions as a bit set: 1 invalid, 4 divide-by-zero, 8 overflow,
 * 16 underflow, 32 inexact (the MXCSR flag positions).
 */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef __int128 s128;

static int mode_of(const char *rm) {
  if (strcmp(rm, "rne") == 0) return FE_TONEAREST;
  if (strcmp(rm, "rdn") == 0) return FE_DOWNWARD;
  if (strcmp(rm, "rup") == 0) return FE_UPWARD;
  if (strcmp(rm, "rtz") == 0) return FE_TOWARDZERO;
  return -1;
}

static unsigned flags_now(void) {
  unsigned r = 0;
  if (fetestexcept(FE_INVALID)) r |= 1;
  if (fetestexcept(FE_DIVBYZERO)) r |= 4;
  if (fetestexcept(FE_OVERFLOW)) r |= 8;
  if (fetestexcept(FE_UNDERFLOW)) r |= 16;
  if (fetestexcept(FE_INEXACT)) r |= 32;
  return r;
}

/* Out of line, with volatile operands, so that the conversion is done at
 * run time in the mode just set. */
static __attribute__((noinline)) uint64_t conv(const char *op, u128 x) {
  volatile u128 vx = x;
  if (strcmp(op, "u2s") == 0) { volatile float f = (float)vx; uint32_t b; memcpy(&b, (const void *)&f, 4); return b; }
  if (strcmp(op, "s2s") == 0) { volatile float f = (float)(s128)vx; uint32_t b; memcpy(&b, (const void *)&f, 4); return b; }
  if (strcmp(op, "u2d") == 0) { volatile double d = (double)vx; uint64_t b; memcpy(&b, (const void *)&d, 8); return b; }
  { volatile double d = (double)(s128)vx; uint64_t b; memcpy(&b, (const void *)&d, 8); return b; }
}

int main(void) {
  char line[256], op[16], rm[16];
  unsigned long long hi, lo;
  while (fgets(line, sizeof line, stdin)) {
    if (line[0] == '\n' || line[0] == '#') continue;
    if (sscanf(line, "%15s %15s %llx %llx", op, rm, &hi, &lo) != 4) { printf("E bad-args\n"); continue; }
    int m = mode_of(rm);
    if (m < 0 || (strcmp(op, "u2s") && strcmp(op, "s2s") && strcmp(op, "u2d") && strcmp(op, "s2d"))) {
      printf("E unknown %s %s\n", op, rm); continue;
    }
    u128 x = ((u128)hi << 64) | (u128)lo;
    fesetround(m);
    feclearexcept(FE_ALL_EXCEPT);
    uint64_t r = conv(op, x);
    unsigned fl = flags_now();
    fesetround(FE_TONEAREST);
    printf("R %llx %x\n", (unsigned long long)r, fl);
  }
  return 0;
}
