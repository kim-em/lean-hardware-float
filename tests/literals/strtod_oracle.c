/* Copyright (c) 2026 the lean-x86-float contributors.
 * Released under the Apache License 2.0; see LICENSE. */

/*
 * strtod/strtof oracle for the literal-parsing tests (tests/ORACLES.md).
 *
 * Reads lines `T M S` from stdin, where
 *   T is `d` (strtod, binary64) or `f` (strtof, binary32),
 *   M is the rounding mode: `n` nearest-even, `u` upward, `d` downward,
 *     `z` toward zero (set with fesetround before the call),
 *   S is the rest of the line after the single space following M
 *     (possibly empty; may contain spaces).
 * Writes one line per query:
 *   `R <bits-hex> <consumed> <length> <flags-hex> <erange>`
 * where `consumed` is endptr - S, `length` is strlen(S), `flags` are the
 * exceptions raised by the call in MXCSR bit order (OE = 8, UE = 0x10,
 * PE = 0x20; IE = 1, ZE = 4 also reported), cleared before the call, and
 * `erange` is 1 iff errno == ERANGE afterwards.
 * Runs in the "C" locale.  Malformed query lines give `E <message>`.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fenv.h>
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
  setlocale(LC_ALL, "C");
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  char *line = NULL;
  size_t cap = 0;
  ssize_t n;
  while ((n = getline(&line, &cap, stdin)) >= 0) {
    if (n > 0 && line[n - 1] == '\n') line[--n] = 0;
    if (n < 4 || line[1] != ' ' || line[3] != ' ') {
      if (n == 3 && line[1] == ' ') { line[3] = 0; } /* "T M" with empty S, no space */
      else { printf("E malformed\n"); continue; }
    }
    char ty = line[0], mo = line[2];
    const char *s = line + 4;
    if (n == 3) s = line + 3;
    int mode;
    switch (mo) {
      case 'n': mode = FE_TONEAREST; break;
      case 'u': mode = FE_UPWARD; break;
      case 'd': mode = FE_DOWNWARD; break;
      case 'z': mode = FE_TOWARDZERO; break;
      default: printf("E mode\n"); continue;
    }
    char *end = NULL;
    uint64_t bits;
    unsigned fl;
    int erange;
    fesetround(mode);
    feclearexcept(FE_ALL_EXCEPT);
    errno = 0;
    if (ty == 'd') {
      volatile double v = strtod(s, &end);
      fl = flags_now();
      erange = errno == ERANGE;
      double w = v;
      memcpy(&bits, &w, 8);
    } else if (ty == 'f') {
      volatile float v = strtof(s, &end);
      fl = flags_now();
      erange = errno == ERANGE;
      float w = v;
      uint32_t b;
      memcpy(&b, &w, 4);
      bits = b;
    } else {
      fesetround(FE_TONEAREST);
      printf("E type\n");
      continue;
    }
    fesetround(FE_TONEAREST);
    printf("R %llx %ld %zu %x %d\n", (unsigned long long)bits, (long)(end - s), strlen(s), fl,
           erange);
  }
  free(line);
  return 0;
}
