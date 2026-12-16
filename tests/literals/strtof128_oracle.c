/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/*
 * binary128 string-to-float oracle for the binary128 literal tests
 * (`littest f128`, tests/ORACLES.md).  Used as a black box.
 *
 * Where `long double` is binary128 (LDBL_MANT_DIG == 113 and LDBL_MAX_EXP ==
 * 16384, as on AArch64 Linux) it calls strtold; elsewhere it calls glibc's
 * strtof128 on _Float128 (x86-64).  It never uses the x87 format.  Where
 * neither is available it prints `SKIP no binary128 strtold or strtof128`
 * and exits with status 5.
 *
 * The first line of output, before any query is read, names the entry
 * point: `I strtold` or `I strtof128`.
 *
 * Reads lines `M S` from stdin, where
 *   M is the rounding mode: `n` nearest-even, `u` upward, `d` downward,
 *     `z` toward zero (set with fesetround before the call),
 *   S is the rest of the line after the single space following M
 *     (possibly empty; may contain spaces).
 * S is passed to the parser as it is (the caller strips the `l`/`L`
 * suffix).  Writes one line per query:
 *   `R <bits-hex> <consumed> <length> <flags-hex> <erange>`
 * where `bits` is the 128-bit pattern of the result as 32 hex digits;
 * `consumed` is endptr - S, `length` is strlen(S); `flags` are the
 * exceptions raised by the call (IE = 1, ZE = 4, OE = 8, UE = 0x10,
 * PE = 0x20), cleared before the call; and `erange` is 1 iff errno ==
 * ERANGE afterwards.
 * Runs in the "C" locale.  Malformed query lines give `E <message>`.
 */
#define _GNU_SOURCE
#define __STDC_WANT_IEC_60559_TYPES_EXT__ 1
#include <errno.h>
#include <fenv.h>
#include <float.h>
#include <locale.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if LDBL_MANT_DIG == 113 && LDBL_MAX_EXP == 16384
typedef long double q_t;
#define Q_PARSE strtold
#define Q_NAME "strtold"
#define Q_OK 1
#elif defined(__FLT128_MANT_DIG__)
typedef _Float128 q_t;
#define Q_PARSE strtof128
#define Q_NAME "strtof128"
#define Q_OK 1
#else
#define Q_OK 0
#endif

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
#if !Q_OK
  printf("SKIP no binary128 strtold or strtof128\n");
  return 5;
#else
  setlocale(LC_ALL, "C");
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  printf("I %s\n", Q_NAME);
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
    volatile q_t v = Q_PARSE(s, &end);
    unsigned fl = flags_now();
    int erange = errno == ERANGE;
    fesetround(FE_TONEAREST);
    q_t w = v;
    uint64_t lo, hi;
    memcpy(&lo, &w, 8);
    memcpy(&hi, (unsigned char *)&w + 8, 8);
    printf("R %016llx%016llx %ld %zu %x %d\n", (unsigned long long)hi, (unsigned long long)lo,
           (long)(end - s), strlen(s), fl, erange);
  }
  free(line);
  return 0;
#endif
}
