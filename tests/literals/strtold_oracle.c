/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/*
 * strtold oracle for the x87 literal-parsing tests (`littest x87`,
 * tests/ORACLES.md).  Only meaningful where `long double` is the x87
 * extended format (x86-64 System V): at startup it checks that
 * LDBL_MANT_DIG == 64 and LDBL_MAX_EXP == 16384, and otherwise prints
 * `SKIP long double is not the x87 format (...)` and exits with status 5.
 *
 * Reads lines `M S` from stdin, where
 *   M is the rounding mode: `n` nearest-even, `u` upward, `d` downward,
 *     `z` toward zero (set with fesetround before the call),
 *   S is the rest of the line after the single space following M
 *     (possibly empty; may contain spaces).
 * S is passed to strtold as it is (the caller strips the `l`/`L` suffix).
 * Writes one line per query:
 *   `R <bits-hex> <consumed> <length> <flags-hex> <erange>`
 * where `bits` is the 80-bit pattern of the result (sign and exponent in
 * the top 16 bits, then the 64-bit significand with its explicit integer
 * bit), as 20 hex digits; `consumed` is endptr - S, `length` is strlen(S);
 * `flags` are the exceptions raised by the call in MXCSR bit order (IE = 1,
 * ZE = 4, OE = 8, UE = 0x10, PE = 0x20), cleared before the call
 * (fetestexcept reads the x87 status word and MXCSR together); and `erange`
 * is 1 iff errno == ERANGE afterwards.
 * Runs in the "C" locale.  Malformed query lines give `E <message>`.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fenv.h>
#include <float.h>
#include <locale.h>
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

int main(void) {
  if (LDBL_MANT_DIG != 64 || LDBL_MAX_EXP != 16384 || sizeof(long double) < 10) {
    printf("SKIP long double is not the x87 format (LDBL_MANT_DIG=%d LDBL_MAX_EXP=%d)\n",
           (int)LDBL_MANT_DIG, (int)LDBL_MAX_EXP);
    return 5;
  }
  setlocale(LC_ALL, "C");
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  char *line = NULL;
  size_t cap = 0;
  ssize_t n;
  while ((n = getline(&line, &cap, stdin)) >= 0) {
    if (n > 0 && line[n - 1] == '\n') line[--n] = 0;
    const char *s;
    if (n >= 2 && line[1] == ' ') s = line + 2;
    else if (n == 1) s = line + 1; /* "M" with empty S, no space */
    else { printf("E malformed\n"); continue; }
    int mode;
    switch (line[0]) {
      case 'n': mode = FE_TONEAREST; break;
      case 'u': mode = FE_UPWARD; break;
      case 'd': mode = FE_DOWNWARD; break;
      case 'z': mode = FE_TOWARDZERO; break;
      default: printf("E mode\n"); continue;
    }
    char *end = NULL;
    fesetround(mode);
    feclearexcept(FE_ALL_EXCEPT);
    errno = 0;
    volatile long double v = strtold(s, &end);
    unsigned fl = flags_now();
    int erange = errno == ERANGE;
    fesetround(FE_TONEAREST);
    long double w = v;
    unsigned char b[sizeof(long double)];
    memcpy(b, &w, sizeof w);
    uint64_t lo;
    uint16_t hi;
    memcpy(&lo, b, 8);
    memcpy(&hi, b + 8, 2);
    printf("R %04x%016llx %ld %zu %x %d\n", (unsigned)hi, (unsigned long long)lo, (long)(end - s),
           strlen(s), fl, erange);
  }
  free(line);
  return 0;
}
