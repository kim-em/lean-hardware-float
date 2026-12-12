/* Copyright (c) 2026 the lean-x86-float contributors.
 * Released under the Apache License 2.0; see LICENSE. */

/*
 * Shortest-printing oracle for printtest (tests/ORACLES.md).
 *
 * Independent of the Lean algorithm: it uses glibc's correctly rounded
 * printf("%.*e"), which honours the current rounding mode, and strtod /
 * strtof.  Queries on stdin, one per line:
 *
 *   `K T HEX`  T = d (binary64) or f (binary32), HEX the bit pattern of a
 *              finite value.  For k = 1, 2, ... the k-significant-digit
 *              decimals just below and just above |x| are printf("%.*e")
 *              under FE_DOWNWARD and FE_UPWARD, the nearest one under
 *              FE_TONEAREST; k is the first count for which one of them
 *              reads back (strtod/strtof, nearest) as |x|.
 *              Answer: `K k NEAREST RT` with NEAREST the FE_TONEAREST
 *              string at that k and RT = 1 iff it reads back as |x|.
 *   `C T STR`  Answer: `B HEX`, the bits of strtod(STR) / strtof(STR)
 *              (round to nearest), or `E` if STR is not consumed entirely.
 *
 * Runs in the "C" locale.
 */
#define _GNU_SOURCE
#include <fenv.h>
#include <locale.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int reads_back(char ty, const char *s, double xd, float xf) {
  if (ty == 'd') { double r = strtod(s, NULL); return memcmp(&r, &xd, 8) == 0; }
  float r = strtof(s, NULL);
  return memcmp(&r, &xf, 4) == 0;
}

int main(void) {
  setlocale(LC_ALL, "C");
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  char *line = NULL;
  size_t cap = 0;
  ssize_t n;
  char buf[64], near[64];
  while ((n = getline(&line, &cap, stdin)) >= 0) {
    if (n > 0 && line[n - 1] == '\n') line[--n] = 0;
    if (n < 5 || line[1] != ' ' || line[3] != ' ') { printf("E\n"); continue; }
    char q = line[0], ty = line[2];
    const char *arg = line + 4;
    if (q == 'C') {
      char *end = NULL;
      fesetround(FE_TONEAREST);
      if (ty == 'd') {
        double r = strtod(arg, &end);
        uint64_t u; memcpy(&u, &r, 8);
        if (*end) printf("E\n"); else printf("B %llx\n", (unsigned long long)u);
      } else {
        float r = strtof(arg, &end);
        uint32_t u; memcpy(&u, &r, 4);
        if (*end && !(end[0] == 'f' && end[1] == 0)) printf("E\n"); else printf("B %x\n", u);
      }
      continue;
    }
    unsigned long long bits = strtoull(arg, NULL, 16);
    double xd = 0; float xf = 0;
    if (ty == 'd') { uint64_t u = bits & 0x7fffffffffffffffULL; memcpy(&xd, &u, 8); }
    else { uint32_t u = (uint32_t)bits & 0x7fffffffu; memcpy(&xf, &u, 4); xd = xf; }
    int maxk = ty == 'd' ? 17 : 9, found = 0;
    for (int k = 1; k <= maxk && !found; k++) {
      int modes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TONEAREST};
      for (int i = 0; i < 3; i++) {
        fesetround(modes[i]);
        snprintf(buf, sizeof buf, "%.*e", k - 1, xd);
        fesetround(FE_TONEAREST);
        if (i == 2) strcpy(near, buf);
        if (reads_back(ty, buf, xd, xf)) found = 1;
      }
      if (found) printf("K %d %s %d\n", k, near, reads_back(ty, near, xd, xf));
    }
    if (!found) printf("E\n");
  }
  return 0;
}
