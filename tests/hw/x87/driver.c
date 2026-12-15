/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/* x87 hardware differential-testing driver for lean-hardware-float
 * (PLAN.md, Testing 11; milestone 20a).
 *
 * Reads commands from stdin, one per line, and writes one result line per
 * command to stdout.  All numbers are hexadecimal without a 0x prefix.
 *
 *   <op> <cw> <a>
 *       Execute the stub x87_<op> (see ops.S) on the operand a (in the
 *       op's memory format: 32, 64 or 80 bits, or a 16, 32 or 64-bit
 *       integer), after `fninit` and `fldcw cw`.
 *       Output:  "R <result> <sw>"
 *       where <result> is the destination in its memory format (80 bits
 *       for the register results, stored with fstp m80fp) and <sw> the
 *       status word read with fnstsw right after the instruction (with the
       exception flags of the result store ORed in, see ops.S).  The ops
       cvts128 and cvtu128 are the C compiler's long double to 128-bit
       integer conversions, not instructions (see below).
 *       The destination memory is prefilled with 0x5a bytes and only the
 *       destination's width is reported.
 *       <op> may carry the suffix `_late`: the deliberately broken stubs
 *       that read the status word after the result store (fault injection).
 *       cw must leave all six exception masks set (cw & 0x3f == 0x3f):
 *       unmasked x87 exceptions are not supported by this driver (part
 *       20d); otherwise the output is "E unmasked <op>".
 *   cpu
 *       Output: "C <vendor> ldbl=<LDBL_MANT_DIG>/<sizeof(long double)> <model name>"
 *   ops
 *       Output: "O <op> <op> ..." listing every op (without `_late`).
 *   sweep <op> <cw> <start> <count>
 *       Run <op> (an op with an operand of at most 64 bits) on every
 *       operand a in [start, start + count) and write, for each, a 16-byte
 *       little-endian binary record to stdout: the 10 result bytes, the
 *       status word as uint16, and 4 zero bytes.  Used for the exhaustive
 *       2^32 sweeps of fld m32fp and fild m32int.
 *
 * Unknown ops produce "E unknown-op <op>", malformed lines "E bad-args <op>".
 * The caller's control word and MXCSR are restored by every stub.
 */
#include <cpuid.h>
#include <fenv.h>
#include <float.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*stub_t)(const void *, void *, uint32_t, uint16_t *);

/* name, operand bytes, result bytes */
#define STUBS(X)                                                              \
  X(fld32, 4, 10) X(fld64, 8, 10) X(fld80, 10, 10)                            \
  X(fild16, 2, 10) X(fild32, 4, 10) X(fild64, 8, 10)                          \
  X(fst32, 10, 4) X(fstp32, 10, 4) X(fst64, 10, 8) X(fstp64, 10, 8)           \
  X(fist16, 10, 2) X(fist32, 10, 4)                                           \
  X(fistp16, 10, 2) X(fistp32, 10, 4) X(fistp64, 10, 8)                       \
  X(fisttp16, 10, 2) X(fisttp32, 10, 4) X(fisttp64, 10, 8)                    \
  X(fchs, 10, 10) X(fabs, 10, 10) X(fxam, 10, 10)                            \
  X(cvts128, 10, 16) X(cvtu128, 10, 16)

#define DECL(n, i, o)                                                         \
  extern void x87_##n(const void *, void *, uint32_t, uint16_t *);            \
  extern void x87_##n##_late(const void *, void *, uint32_t, uint16_t *);
STUBS(DECL)

/* cvts128, cvtu128: not x87 instructions but the C compiler's conversions
 * `(__int128)` and `(unsigned __int128)` of a `long double` (on x86-64
 * GCC and Clang, a call to the runtime's __fixxfti and __fixunsxfti), run
 * under the given control word.  The "status word" is the C exception flags
 * (fetestexcept, whose x86 bits are the status-word positions).  C11
 * 6.3.1.4p1 leaves an out-of-range conversion undefined, so the harness
 * only checks the in-range results: the value, and no invalid flag.  They
 * have no `_late` variant (the same function). */
typedef __int128 s128;
typedef unsigned __int128 u128;
__attribute__((noinline)) static s128 to_s128(volatile long double *x) { return (s128)*x; }
__attribute__((noinline)) static u128 to_u128(volatile long double *x) { return (u128)*x; }

static void c_conv(const void *in, void *out, uint32_t cw, uint16_t *sw, int sign) {
  uint16_t old, cw16 = (uint16_t)cw;
  volatile long double x;
  memset((void *)&x, 0, sizeof x);
  memcpy((void *)&x, in, 10);
  __asm__ volatile("fnstcw %0" : "=m"(old));
  __asm__ volatile("fldcw %0" : : "m"(cw16));
  feclearexcept(FE_ALL_EXCEPT);
  u128 r = sign ? (u128)to_s128(&x) : to_u128(&x);
  int fl = fetestexcept(FE_ALL_EXCEPT);
  __asm__ volatile("fldcw %0" : : "m"(old));
  feclearexcept(FE_ALL_EXCEPT);
  memcpy(out, &r, 16);
  *sw = (uint16_t)(fl & 0x3f);
}
void x87_cvts128(const void *in, void *out, uint32_t cw, uint16_t *sw) { c_conv(in, out, cw, sw, 1); }
void x87_cvtu128(const void *in, void *out, uint32_t cw, uint16_t *sw) { c_conv(in, out, cw, sw, 0); }
void x87_cvts128_late(const void *in, void *out, uint32_t cw, uint16_t *sw) { c_conv(in, out, cw, sw, 1); }
void x87_cvtu128_late(const void *in, void *out, uint32_t cw, uint16_t *sw) { c_conv(in, out, cw, sw, 0); }

struct entry { const char *name; stub_t fn, late; int in, out; };
#define ENT(n, i, o) { #n, x87_##n, x87_##n##_late, i, o },
static const struct entry table[] = { STUBS(ENT) };
#define NTABLE (sizeof table / sizeof table[0])

static void print_cpu(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  char vendor[13] = {0};
  __get_cpuid(0, &a, &b, &c, &d);
  memcpy(vendor, &b, 4); memcpy(vendor + 4, &d, 4); memcpy(vendor + 8, &c, 4);
  char model[49] = {0};
  for (unsigned i = 0; i < 3; i++) {
    __get_cpuid(0x80000002 + i, &a, &b, &c, &d);
    memcpy(model + 16 * i, &a, 4); memcpy(model + 16 * i + 4, &b, 4);
    memcpy(model + 16 * i + 8, &c, 4); memcpy(model + 16 * i + 12, &d, 4);
  }
  char *m = model; while (*m == ' ') m++;
  printf("C %s ldbl=%d/%d %s\n", vendor, LDBL_MANT_DIG, (int)sizeof(long double), m);
}

/* Parse a hex number of up to 32 digits into 16 little-endian bytes. */
static int parse_hex(const char *s, uint8_t out[16]) {
  memset(out, 0, 16);
  size_t n = strlen(s);
  if (n == 0 || n > 32) return 0;
  for (size_t k = 0; k < n; k++) {
    char ch = s[n - 1 - k];
    int v;
    if (ch >= '0' && ch <= '9') v = ch - '0';
    else if (ch >= 'a' && ch <= 'f') v = ch - 'a' + 10;
    else if (ch >= 'A' && ch <= 'F') v = ch - 'A' + 10;
    else return 0;
    out[k / 2] |= (uint8_t)(v << (4 * (k % 2)));
  }
  return 1;
}

/* Bytes beyond the operand width must be zero. */
static int fits(const uint8_t v[16], int width) {
  for (int k = width; k < 16; k++) if (v[k]) return 0;
  return 1;
}

static void print_hex(const uint8_t *v, int width) {
  int k = width - 1;
  while (k > 0 && v[k] == 0) k--;
  printf("%x", v[k]);
  for (k--; k >= 0; k--) printf("%02x", v[k]);
}

static const struct entry *find(const char *name, int *late) {
  size_t n = strlen(name);
  *late = n > 5 && strcmp(name + n - 5, "_late") == 0;
  size_t base = *late ? n - 5 : n;
  for (size_t i = 0; i < NTABLE; i++)
    if (strlen(table[i].name) == base && strncmp(name, table[i].name, base) == 0)
      return &table[i];
  return NULL;
}

static void sweep(const struct entry *e, stub_t fn, uint32_t cw, uint64_t start, uint64_t count) {
  static unsigned char buf[16 * 4096];
  size_t k = 0;
  uint8_t in[16] __attribute__((aligned(16)));
  uint8_t out[16] __attribute__((aligned(16)));
  memset(in, 0, sizeof in);
  for (uint64_t i = 0; i < count; i++) {
    uint64_t a = start + i;
    memcpy(in, &a, 8);
    memset(out, 0x5a, sizeof out);
    uint16_t sw = 0;
    fn(in, out, cw, &sw);
    memset(buf + k, 0, 16);
    memcpy(buf + k, out, (size_t)e->out);
    memcpy(buf + k + 10, &sw, 2);
    k += 16;
    if (k == sizeof buf) { fwrite(buf, 1, k, stdout); k = 0; }
  }
  if (k) fwrite(buf, 1, k, stdout);
}

int main(void) {
  char line[512];
  char op[64], cws[64], as[64], ss[64], cs[64];
  while (fgets(line, sizeof line, stdin)) {
    if (line[0] == '\n' || line[0] == '#') continue;
    int n = sscanf(line, "%63s %63s %63s %63s %63s", op, cws, as, ss, cs);
    if (n < 1) continue;
    if (strcmp(op, "cpu") == 0) { print_cpu(); fflush(stdout); continue; }
    if (strcmp(op, "ops") == 0) {
      printf("O");
      for (size_t i = 0; i < NTABLE; i++) printf(" %s", table[i].name);
      printf("\n"); fflush(stdout); continue;
    }
    if (strcmp(op, "sweep") == 0) {
      /* sweep <op> <cw> <start> <count>: shift the fields */
      int late;
      uint8_t cwv[16], st[16], ct[16];
      const struct entry *e = n == 5 ? find(cws, &late) : NULL;
      if (!e || e->in > 8 || e->out > 10 || !parse_hex(as, cwv) || !fits(cwv, 2) || !parse_hex(ss, st) ||
          !fits(st, 8) || !parse_hex(cs, ct) || !fits(ct, 8)) {
        printf("E bad-args sweep\n"); fflush(stdout); continue;
      }
      uint32_t cw = (uint32_t)cwv[0] | ((uint32_t)cwv[1] << 8);
      if ((cw & 0x3f) != 0x3f) { printf("E unmasked %s\n", cws); fflush(stdout); continue; }
      uint64_t start, count;
      memcpy(&start, st, 8); memcpy(&count, ct, 8);
      sweep(e, late ? e->late : e->fn, cw, start, count);
      fflush(stdout);
      continue;
    }
    int late;
    const struct entry *e = find(op, &late);
    if (!e) { printf("E unknown-op %s\n", op); continue; }
    uint8_t cwv[16];
    uint8_t in[16] __attribute__((aligned(16)));
    uint8_t out[16] __attribute__((aligned(16)));
    if (n != 3 || !parse_hex(cws, cwv) || !fits(cwv, 2) || !parse_hex(as, in) || !fits(in, e->in)) {
      printf("E bad-args %s\n", op);
      continue;
    }
    uint32_t cw = (uint32_t)cwv[0] | ((uint32_t)cwv[1] << 8);
    if ((cw & 0x3f) != 0x3f) { printf("E unmasked %s\n", op); continue; }
    memset(out, 0x5a, sizeof out);
    uint16_t sw = 0;
    (late ? e->late : e->fn)(in, out, cw, &sw);
    printf("R ");
    print_hex(out, e->out);
    printf(" %x\n", sw);
  }
  return 0;
}
