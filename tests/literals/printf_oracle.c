/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/*
 * printf oracle for `printtest printf` (tests/ORACLES.md): glibc's
 * snprintf run as a black box.  Queries on stdin, one per line:
 *
 *   `T M HEX SPEC`  T = d (double), f (float, passed to snprintf as a
 *                   double, the default argument promotion), l (x87 long
 *                   double), q (binary128); M = n/u/d/z, the rounding mode
 *                   set with fesetround; HEX the bit pattern (l: 20 hex
 *                   digits, sign and exponent then the 64-bit significand;
 *                   q: 32 hex digits); SPEC the rest of the line, a
 *                   conversion specification without a length modifier
 *                   (`L` is added for l and q).
 *
 * Answer: `R OUT`, OUT the text written (the rest of the line, trailing
 * spaces included); `U` when the query cannot be run here (q on a target
 * without binary128 `long double` and with a SPEC that strfromf128 does not
 * accept: strfromf128 takes only `%[.precision]{aAeEfFgG}`), or `SKIP ...`
 * when the type is not available (l where long double is not the x87
 * format, q without binary128).  The probe `P T 0 x` answers `P ok` or
 * `SKIP ...`; for q, `P strtold` or `P strfromf128`, the entry point used.
 *
 * Runs in the "C" locale.
 */
#define _GNU_SOURCE
#define __STDC_WANT_IEC_60559_TYPES_EXT__ 1
#include <fenv.h>
#include <float.h>
#include <locale.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define X87_OK (LDBL_MANT_DIG == 64 && LDBL_MAX_EXP == 16384)
#define LDQ_OK (LDBL_MANT_DIG == 113 && LDBL_MAX_EXP == 16384)
#if !LDQ_OK && defined(__FLT128_MANT_DIG__)
#define F128_OK 1
#else
#define F128_OK 0
#endif

static char out[65536];

static int set_mode(char m) {
  switch (m) {
  case 'n': return fesetround(FE_TONEAREST);
  case 'u': return fesetround(FE_UPWARD);
  case 'd': return fesetround(FE_DOWNWARD);
  case 'z': return fesetround(FE_TOWARDZERO);
  default: return -1;
  }
}

/* SPEC with `L` inserted before the conversion character. */
static void with_L(char *dst, size_t n, const char *spec) {
  size_t k = strlen(spec);
  if (k == 0 || k + 2 > n) { dst[0] = 0; return; }
  memcpy(dst, spec, k - 1);
  dst[k - 1] = 'L';
  dst[k] = spec[k - 1];
  dst[k + 1] = 0;
}

/* Whether SPEC is `%[.digits]c`, all strfromf128 accepts. */
static int plain_spec(const char *s) {
  if (*s++ != '%') return 0;
  if (*s == '.') { s++; while (*s >= '0' && *s <= '9') s++; }
  return s[0] && strchr("aAeEfFgG", s[0]) && s[1] == 0;
}

static void split_hex(const char *h, uint64_t *up, uint64_t *lo, size_t lowDigits) {
  size_t n = strlen(h);
  char hi[24] = {0};
  *up = 0;
  if (n > lowDigits) {
    size_t k = n - lowDigits;
    if (k > 20) k = 20;
    memcpy(hi, h, k);
    *up = strtoull(hi, NULL, 16);
    *lo = strtoull(h + n - lowDigits, NULL, 16);
  } else *lo = strtoull(h, NULL, 16);
}

int main(void) {
  setlocale(LC_ALL, "C");
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  char *line = NULL;
  size_t cap = 0;
  ssize_t n;
  char fmt[256];
  while ((n = getline(&line, &cap, stdin)) >= 0) {
    if (n > 0 && line[n - 1] == '\n') line[--n] = 0;
    char ty = line[0], m = n > 2 ? line[2] : 0;
    if (n < 7 || line[1] != ' ' || line[3] != ' ') { printf("E\n"); continue; }
    char *hex = line + 4;
    char *sp = strchr(hex, ' ');
    if (!sp) { printf("E\n"); continue; }
    *sp = 0;
    const char *spec = sp + 1;
    if (ty == 'P') {
      char t = line[2];
      if (t == 'l') {
        if (X87_OK) printf("P ok\n");
        else printf("SKIP long double is not the x87 format (LDBL_MANT_DIG=%d)\n", (int)LDBL_MANT_DIG);
      } else if (t == 'q') {
        if (LDQ_OK) printf("P strtold\n");
        else if (F128_OK) printf("P strfromf128\n");
        else printf("SKIP no binary128\n");
      } else printf("P ok\n");
      continue;
    }
    if (strlen(spec) >= 200 || set_mode(m) != 0) { printf("E\n"); continue; }
    if (ty == 'd' || ty == 'f') {
      unsigned long long bits = strtoull(hex, NULL, 16);
      double x;
      if (ty == 'd') { uint64_t u = bits; memcpy(&x, &u, 8); }
      else { uint32_t u = (uint32_t)bits; float y; memcpy(&y, &u, 4); x = y; }
      snprintf(out, sizeof out, spec, x);
    } else if (ty == 'l') {
#if X87_OK
      uint64_t se, sig;
      split_hex(hex, &se, &sig, 16);
      unsigned char b[sizeof(long double)];
      memset(b, 0, sizeof b);
      memcpy(b, &sig, 8);
      uint16_t se16 = (uint16_t)se;
      memcpy(b + 8, &se16, 2);
      long double x;
      memcpy(&x, b, sizeof x);
      with_L(fmt, sizeof fmt, spec);
      snprintf(out, sizeof out, fmt, x);
#else
      fesetround(FE_TONEAREST);
      printf("SKIP long double is not the x87 format (LDBL_MANT_DIG=%d)\n", (int)LDBL_MANT_DIG);
      continue;
#endif
    } else if (ty == 'q') {
      uint64_t up, lo;
      split_hex(hex, &up, &lo, 16);
#if LDQ_OK
      long double x;
      memcpy(&x, &lo, 8);
      memcpy((unsigned char *)&x + 8, &up, 8);
      with_L(fmt, sizeof fmt, spec);
      snprintf(out, sizeof out, fmt, x);
#elif F128_OK
      if (!plain_spec(spec)) { fesetround(FE_TONEAREST); printf("U\n"); continue; }
      _Float128 x;
      memcpy(&x, &lo, 8);
      memcpy((unsigned char *)&x + 8, &up, 8);
      strfromf128(out, sizeof out, spec, x);
#else
      (void)up; (void)lo;
      fesetround(FE_TONEAREST);
      printf("SKIP no binary128\n");
      continue;
#endif
    } else { fesetround(FE_TONEAREST); printf("E\n"); continue; }
    fesetround(FE_TONEAREST);
    printf("R %s\n", out);
  }
  return 0;
}
