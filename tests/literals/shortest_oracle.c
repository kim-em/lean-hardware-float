/* Copyright (c) 2026 Lean FRO, LLC.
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
 * T = l is the x87 `long double` (x86-64 only), HEX its 80 bits as 20 hex
 * digits (sign and exponent, then the 64-bit significand):
 *
 *   `K l HEX`  as above with printf("%.*Le") and strtold, k up to 21, the
 *              neighbours taken in FE_DOWNWARD, FE_TOWARDZERO and
 *              FE_UPWARD.  A value reads back if strtold's result compares
 *              equal to |x|.  (glibc's %Le reads a pseudo-denormal as a
 *              denormal, ignoring the integer bit, so the caller gives the
 *              equal canonical normal instead.)
 *   `A l HEX`  printf("%La", x) in each of the four rounding modes.
 *              Answer: `A STR BITS SAME`, STR the FE_TONEAREST string, BITS
 *              the 80 bits strtold reads from it, SAME = 1 iff the four
 *              strings are identical.
 *   `C l STR`  Answer: `B HEX`, the 80 bits of strtold(STR) (round to
 *              nearest; a trailing `L` or `l` is allowed), or `E`.
 *   `P l 0`    Answer: `P ok`.  A probe that the x87 queries are available.
 *
 * The `l` queries need `long double` to be the x87 format (LDBL_MANT_DIG ==
 * 64, LDBL_MAX_EXP == 16384, at least 10 bytes).  Elsewhere every `l` query
 * is answered `SKIP long double is not the x87 format (...)`, and the
 * binary64 and binary32 queries still work.
 *
 * T = q is binary128, HEX its 128 bits as 32 hex digits.  Where `long
 * double` is binary128 (LDBL_MANT_DIG == 113, LDBL_MAX_EXP == 16384, as on
 * AArch64) the queries use printf("%.*Le"), printf("%La") and strtold;
 * elsewhere glibc's _Float128 entry points strfromf128 (formats "%.Ne"
 * and "%a") and strtof128.  Never the x87 format.
 *
 *   `K q HEX`  as for `l`, k up to 40.
 *   `A q HEX`  as for `l`, BITS the 128 bits read back.
 *   `C q STR`  as for `l`, the 128 bits of the parse.
 *   `P q 0`    Answer: `P strtold` or `P strtof128`, the entry points used.
 *
 * Where neither exists every `q` query is answered `SKIP no binary128`.
 *
 * Runs in the "C" locale.
 */
#define _GNU_SOURCE
#define __STDC_WANT_IEC_60559_TYPES_EXT__ 1
#include <fenv.h>
#include <float.h>
#include <locale.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static long double ld_of_hex(const char *h) {
  size_t n = strlen(h);
  char hi[8] = {0};
  if (n < 16 || n > 20) return 0;
  memcpy(hi, h, n - 16);
  uint16_t se = (uint16_t)strtoul(hi, NULL, 16);
  uint64_t m = strtoull(h + n - 16, NULL, 16);
  unsigned char b[sizeof(long double)];
  memset(b, 0, sizeof b);
  memcpy(b, &m, 8);
  memcpy(b + 8, &se, 2);
  long double x;
  memcpy(&x, b, sizeof x);
  return x;
}

static void print_ld_bits(long double x) {
  unsigned char b[sizeof(long double)];
  memcpy(b, &x, sizeof b);
  uint16_t se; uint64_t m;
  memcpy(&m, b, 8);
  memcpy(&se, b + 8, 2);
  printf("%04x%016llx", se, (unsigned long long)m);
}

/* The x87 queries (T = l). */
static void query_l(char q, const char *arg) {
  char buf[256], near[256], s0[256];
  if (LDBL_MANT_DIG != 64 || LDBL_MAX_EXP != 16384 || sizeof(long double) < 10) {
    printf("SKIP long double is not the x87 format (LDBL_MANT_DIG=%d LDBL_MAX_EXP=%d)\n",
           (int)LDBL_MANT_DIG, (int)LDBL_MAX_EXP);
    return;
  }
  if (q == 'P') { printf("P ok\n"); return; }
  if (q == 'C') {
    char tmp[4096];
    size_t n = strlen(arg);
    if (n >= sizeof tmp) { printf("E\n"); return; }
    memcpy(tmp, arg, n + 1);
    if (n > 0 && (tmp[n - 1] == 'L' || tmp[n - 1] == 'l')) tmp[n - 1] = 0;
    char *end = NULL;
    fesetround(FE_TONEAREST);
    long double r = strtold(tmp, &end);
    if (*end || end == tmp) { printf("E\n"); return; }
    printf("B "); print_ld_bits(r); printf("\n");
    return;
  }
  long double x = ld_of_hex(arg);
  if (q == 'A') {
    int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    int same = 1;
    for (int i = 0; i < 4; i++) {
      fesetround(modes[i]);
      snprintf(buf, sizeof buf, "%La", x);
      if (i == 0) strcpy(s0, buf); else if (strcmp(buf, s0)) same = 0;
    }
    fesetround(FE_TONEAREST);
    long double r = strtold(s0, NULL);
    printf("A %s ", s0); print_ld_bits(r); printf(" %d\n", same);
    return;
  }
  long double ax = fabsl(x);
  int found = 0;
  for (int k = 1; k <= 21 && !found; k++) {
    int modes[4] = {FE_DOWNWARD, FE_TOWARDZERO, FE_UPWARD, FE_TONEAREST};
    for (int i = 0; i < 4; i++) {
      fesetround(modes[i]);
      snprintf(buf, sizeof buf, "%.*Le", k - 1, ax);
      fesetround(FE_TONEAREST);
      if (i == 3) strcpy(near, buf);
      if (strtold(buf, NULL) == ax) found = 1;
    }
    if (found) printf("K %d %s %d\n", k, near, strtold(near, NULL) == ax);
  }
  if (!found) printf("E\n");
}

/* The binary128 queries (T = q). */
#if LDBL_MANT_DIG == 113 && LDBL_MAX_EXP == 16384
typedef long double q_t;
#define Q_NAME "strtold"
#define Q_OK 1
static q_t q_parse(const char *s, char **end) { return strtold(s, end); }
static void q_fmt_e(char *buf, size_t n, int prec, q_t x) { snprintf(buf, n, "%.*Le", prec, x); }
static void q_fmt_a(char *buf, size_t n, q_t x) { snprintf(buf, n, "%La", x); }
#elif defined(__FLT128_MANT_DIG__)
typedef _Float128 q_t;
#define Q_NAME "strtof128"
#define Q_OK 1
static q_t q_parse(const char *s, char **end) { return strtof128(s, end); }
static void q_fmt_e(char *buf, size_t n, int prec, q_t x) {
  char f[16];
  snprintf(f, sizeof f, "%%.%de", prec);
  strfromf128(buf, n, f, x);
}
static void q_fmt_a(char *buf, size_t n, q_t x) { strfromf128(buf, n, "%a", x); }
#else
#define Q_OK 0
#endif

#if Q_OK
static q_t q_of_hex(const char *h) {
  size_t n = strlen(h);
  char hi[20] = {0};
  uint64_t lo = 0, up = 0;
  if (n > 16) {
    if (n > 32) n = 32;
    memcpy(hi, h, n - 16);
    up = strtoull(hi, NULL, 16);
    lo = strtoull(h + n - 16, NULL, 16);
  } else lo = strtoull(h, NULL, 16);
  q_t x;
  memcpy(&x, &lo, 8);
  memcpy((unsigned char *)&x + 8, &up, 8);
  return x;
}

static void print_q_bits(q_t x) {
  uint64_t lo, up;
  memcpy(&lo, &x, 8);
  memcpy(&up, (unsigned char *)&x + 8, 8);
  printf("%016llx%016llx", (unsigned long long)up, (unsigned long long)lo);
}
#endif

static void query_q(char q, const char *arg) {
#if !Q_OK
  (void)q; (void)arg;
  printf("SKIP no binary128\n");
#else
  char buf[512], near[512], s0[512];
  if (q == 'P') { printf("P %s\n", Q_NAME); return; }
  if (q == 'C') {
    char tmp[4096];
    size_t n = strlen(arg);
    if (n >= sizeof tmp) { printf("E\n"); return; }
    memcpy(tmp, arg, n + 1);
    if (n > 0 && (tmp[n - 1] == 'L' || tmp[n - 1] == 'l')) tmp[n - 1] = 0;
    char *end = NULL;
    fesetround(FE_TONEAREST);
    q_t r = q_parse(tmp, &end);
    if (*end || end == tmp) { printf("E\n"); return; }
    printf("B "); print_q_bits(r); printf("\n");
    return;
  }
  q_t x = q_of_hex(arg);
  if (q == 'A') {
    int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    int same = 1;
    for (int i = 0; i < 4; i++) {
      fesetround(modes[i]);
      q_fmt_a(buf, sizeof buf, x);
      if (i == 0) strcpy(s0, buf); else if (strcmp(buf, s0)) same = 0;
    }
    fesetround(FE_TONEAREST);
    q_t r = q_parse(s0, NULL);
    printf("A %s ", s0); print_q_bits(r); printf(" %d\n", same);
    return;
  }
  q_t ax = x < 0 ? -x : x;
  int found = 0;
  for (int k = 1; k <= 40 && !found; k++) {
    int modes[4] = {FE_DOWNWARD, FE_TOWARDZERO, FE_UPWARD, FE_TONEAREST};
    for (int i = 0; i < 4; i++) {
      fesetround(modes[i]);
      q_fmt_e(buf, sizeof buf, k - 1, ax);
      fesetround(FE_TONEAREST);
      if (i == 3) strcpy(near, buf);
      if (q_parse(buf, NULL) == ax) found = 1;
    }
    if (found) printf("K %d %s %d\n", k, near, q_parse(near, NULL) == ax);
  }
  if (!found) printf("E\n");
#endif
}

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
    if (ty == 'l') { query_l(q, arg); continue; }
    if (ty == 'q') { query_q(q, arg); continue; }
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
