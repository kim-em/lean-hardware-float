/* Copyright (c) 2026 the lean-x86-float contributors.
 * Released under the Apache License 2.0; see LICENSE. */

/* Oracle for the binary16 and bfloat16 exhaustive tests (tests/ORACLES.md).
 *
 * Two oracles, written independently of the Lean library:
 *
 *  A ("soft"): integer arithmetic.  Each operation computes its exact
 *    result as m * 2^e (m an unsigned 128-bit integer) plus a sticky bit
 *    meaning "strictly more than m * 2^e, by less than 2^e", and rounds it
 *    with round_to() below, written from IEEE 754-2019 sections 4.3, 7.4,
 *    7.5 and 7.6 (tininess detected after rounding, as SSE does) and the
 *    SSE NaN and exception-priority rules of the Intel SDM Vol. 1 (4.8.3.5,
 *    Table 4-7, 4.9.2).  Every operation, format and rounding mode.
 *
 *  B ("hw"): the host's floating-point instructions.  A binary16 or
 *    bfloat16 operation is run as the binary32 SSE instruction (addss,
 *    subss, mulss, divss, sqrtss) on the operands widened to binary32,
 *    rounded toward zero, with the low bit set if inexact (round to odd at
 *    24 bits, which is at least p + 2 bits, so rounding it again to p bits
 *    is correct in every mode), then narrowed:
 *      - binary16: F16C vcvtps2ph with the rounding immediate (every mode,
 *        and the overflow, underflow and precision flags);
 *      - bfloat16, nearest-even: AVX512-BF16 vcvtneps2bf16 when the CPU
 *        has it (it treats binary32 subnormals as zero, so those
 *        intermediates use a bit-level round instead, and the two are
 *        compared wherever both apply); directed modes: the binary32
 *        instruction in the same mode, then the directed truncation to the
 *        nested bfloat16 grid.
 *    Invalid and divide-by-zero come from the SSE instruction.  For
 *    binary16 the denormal-operand flag cannot come from hardware (binary16
 *    subnormals are binary32 normals), so B adds it by the SDM priority
 *    rule; for bfloat16 the binary32 instruction raises it itself.
 *    Conversions: vcvtph2ps (binary16 -> binary32), vcvtps2ph (binary32 ->
 *    binary16, all flags from hardware), binary64 -> binary16 by cvtsd2ss
 *    rounded to odd (operands outside binary32's normal range clamped to a
 *    value that rounds identically) then vcvtps2ph; bfloat16 widening by
 *    cvtss2sd (and back with cvtsd2ss); binary32 -> bfloat16 by the
 *    narrowing above (results only); binary64 -> bfloat16 by cvtsd2ss
 *    (rounded to odd, or in the same direction) then that narrowing.
 *    Which bits each B result checks is returned in a mask.
 *    min, max, the comparisons and classification: the binary32
 *    instruction (minss, maxss, ucomiss, comiss, cmpss with predicates
 *    EQ_OQ, LT_OS, LE_OS, UNORD_Q; float compares) on the operands widened
 *    to binary32 (vcvtph2ps for binary16 numbers, the bits of a binary16
 *    NaN so that a signalling NaN stays signalling; the shift for
 *    bfloat16); min and max map the binary32 result back to the operand it
 *    is.  For binary16 DE is again added by rule; for bfloat16 all flags
 *    come from the instruction.  neg, abs: the binary32 negation and
 *    absolute value (xorps, andps), narrowed exactly (binary16 SNaNs, which
 *    vcvtph2ps would quiet, are skipped).
 *
 * Commands (formats f16 bf16; ops add sub mul div sqrt cvt.f32 cvt.f64
 * from.f32 from.f64, and min max ucomi comi eq lt le unordered (binary) and
 * cls neg abs (unary), which ignore the rounding mode; modes rne rdn rup
 * rtz rna rod; numbers in hex).  The 16-bit "result" of the new ops: min,
 * max, neg, abs: the result bits; ucomi, comi: the RFLAGS bits ZF (0x40),
 * PF (0x04), CF (0x01) (unordered 0x45, less 0x01, equal 0x40, greater 0);
 * eq, lt, le, unordered: 1 or 0; cls: 0 zero, 1 subnormal, 2 normal,
 * 3 infinity, 4 quiet NaN, 5 signalling NaN.  Flags: IE for any NaN (comi,
 * lt, le, min, max) or a signalling NaN only (ucomi, eq, unordered), DE when
 * no operand is a NaN and some operand is subnormal (SDM 4.9.1.6; Intel SDM
 * MINSS/MAXSS/UCOMISS/COMISS/CMPSS); none for cls, neg, abs.
 *
 *   stream <fmt> <op> <rm> <start> <count>
 *       For each index i in [start, start + count) write a 4-byte
 *       little-endian record (result16 | flags << 16) of oracle A.  The
 *       operands are a = i >> 16, b = i & 0xffff for binary ops; a = i for
 *       unary ops on the 16-bit format; i is the binary32 operand for
 *       from.f32.  (Ops with a 16-bit result only.)
 *   list <fmt> <op> <rm> range <start> <count>
 *   list <fmt> <op> <rm> random <seed> <count>
 *   list <fmt> <op> <rm> edge
 *       Write 24-byte records: operand (u64: a << 16 | b for binary ops,
 *       otherwise the source bits), result (u64), flags (u64) of oracle A.
 *       `random` draws operands from a seeded splitmix64 stream (uniform
 *       for 16-bit operands; biased towards the destination's range and
 *       rounding boundaries for from.f32 and from.f64); `edge` gives every
 *       pair (every operand, for unary ops) of a list of special values.
 *   selfcheck <fmt> <op> <rm> <start> <count> [threads]
 *   selfcheck <fmt> <op> <rm> random <seed> <count> [threads]
 *       Compare A with B on every index (or a seeded sample) and print a
 *       summary line `TOTAL SELFCHECK ... checked=<n> skipped=<n> failures=<n>`
 *       (skipped: B has no prediction); at most 20 mismatches are printed.
 *       Exit status 1 on any mismatch, 4 if nothing was checked.  Other
 *       exit statuses: 2 bad arguments, 3 internal or I/O error (never a
 *       mismatch), 77 if B is unavailable for the whole format (binary16
 *       without F16C): a line `SKIP ...` is printed, nothing is compared.
 *       A trailing `--fault swap|ulp|nan|flag|zerosign` breaks A on purpose
 *       (fault injection: the comparison must then fail).
 *   eval <fmt> <op> <rm> <a> [<b>]
 *       Print A's and B's results: `A <res> <flags> B <res> <flags> <mask>`.
 *   cpu
 *       Print `C f16c=<0|1> avx512bf16=<0|1> <model name>`.
 *
 * Environment: HALF_ORACLE_NO_F16C=1 pretends the CPU has no F16C (to test
 * the skip path on a machine that has it).
 *
 * The caller's MXCSR is saved and restored around every hardware step; all
 * exceptions stay masked.
 */
#define _GNU_SOURCE
#include <cpuid.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef __int128 i128;

enum { IE = 1, DE = 2, ZE = 4, OE = 8, UE = 0x10, PE = 0x20 };
enum { RNE, RDN, RUP, RTZ, RNA, ROD };
enum { ADD, SUB, MUL, DIV, SQRT, CVT32, CVT64, FROM32, FROM64,
       MIN, MAX, UCOMI, COMI, EQ, LT, LE, UNORD, CLS, NEG, ABS, NOPS };

typedef struct { int E, P; } fmt_t; /* exponent bits, precision with hidden bit */
static const fmt_t F16 = {5, 11}, BF16 = {8, 8}, F32 = {8, 24}, F64 = {11, 53};

typedef struct { uint64_t bits; unsigned fl; } res_t;

static int bias(fmt_t f) { return (1 << (f.E - 1)) - 1; }
static int emin(fmt_t f) { return 1 - bias(f); }
static int emax(fmt_t f) { return bias(f); }
static unsigned expmax(fmt_t f) { return (1u << f.E) - 1; }
static uint64_t sbit(fmt_t f) { return 1ULL << (f.E + f.P - 1); }
static uint64_t fracmask(fmt_t f) { return (1ULL << (f.P - 1)) - 1; }
static uint64_t qbit(fmt_t f) { return 1ULL << (f.P - 2); }
static int sgn(fmt_t f, uint64_t x) { return (x >> (f.E + f.P - 1)) & 1; }
static unsigned bexp(fmt_t f, uint64_t x) { return (x >> (f.P - 1)) & expmax(f); }
static uint64_t frac(fmt_t f, uint64_t x) { return x & fracmask(f); }
static int isnan_(fmt_t f, uint64_t x) { return bexp(f, x) == expmax(f) && frac(f, x) != 0; }
static int issnan(fmt_t f, uint64_t x) { return isnan_(f, x) && !(frac(f, x) & qbit(f)); }
static int isinf_(fmt_t f, uint64_t x) { return bexp(f, x) == expmax(f) && frac(f, x) == 0; }
static int iszero(fmt_t f, uint64_t x) { return bexp(f, x) == 0 && frac(f, x) == 0; }
static int issub(fmt_t f, uint64_t x) { return bexp(f, x) == 0 && frac(f, x) != 0; }
static uint64_t enc(fmt_t f, int s, uint64_t be, uint64_t m) {
  return (s ? sbit(f) : 0) | (be << (f.P - 1)) | m;
}
static uint64_t inf_(fmt_t f, int s) { return enc(f, s, expmax(f), 0); }
static uint64_t zero_(fmt_t f, int s) { return enc(f, s, 0, 0); }
static uint64_t defnan(fmt_t f) { return enc(f, 1, expmax(f), qbit(f)); }
/* Significand and exponent of a finite value: |x| = sig * 2^qexp. */
static uint64_t sig(fmt_t f, uint64_t x) {
  return bexp(f, x) == 0 ? frac(f, x) : frac(f, x) | (1ULL << (f.P - 1));
}
static int qexp(fmt_t f, uint64_t x) {
  int be = bexp(f, x) == 0 ? 1 : (int)bexp(f, x);
  return be - bias(f) - (f.P - 1);
}

static int msb128(u128 m) {
  uint64_t hi = (uint64_t)(m >> 64);
  return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll((uint64_t)m);
}

/* Round m * 2^e (+ sticky) to an integer multiple q of 2^Q in mode rm. */
static u128 rnd_at(u128 m, int e, int sticky, int Q, int rm, int neg, int *inexact) {
  if (Q <= e) {
    if (sticky || e - Q > 60) { fprintf(stderr, "internal: rnd_at precision\n"); exit(3); }
    *inexact = 0;
    return m << (e - Q);
  }
  int sh = Q - e, cmp; /* cmp: remainder below (-1), at (0) or above (1) half */
  u128 q, r;
  if (sh >= 127) {
    q = 0; cmp = -1; *inexact = 1; /* m < 2^126 < half */
  } else {
    q = m >> sh;
    r = m & (((u128)1 << sh) - 1);
    u128 half = (u128)1 << (sh - 1);
    cmp = r > half ? 1 : r < half ? -1 : (sticky ? 1 : 0);
    *inexact = r != 0 || sticky;
  }
  int inc = 0;
  switch (rm) {
    case RNE: inc = cmp > 0 || (cmp == 0 && (q & 1)); break;
    case RNA: inc = cmp >= 0; break;
    case RTZ: inc = 0; break;
    case RUP: inc = *inexact && !neg; break;
    case RDN: inc = *inexact && neg; break;
    case ROD: inc = *inexact && !(q & 1); break;
  }
  return q + inc;
}

/* Round (-1)^neg * (m * 2^e + sticky) to format f.  m > 0; when sticky is
 * set, m must have at least p + 2 bits. */
static res_t round_to(fmt_t f, int rm, int neg, u128 m, int e, int sticky) {
  res_t r;
  int L = msb128(m), E = L + e; /* binade: 2^E <= |x| < 2^(E+1) */
  int Q = (E > emin(f) ? E : emin(f)) - (f.P - 1);
  int inexact;
  u128 q = rnd_at(m, e, sticky, Q, rm, neg, &inexact);
  if (q == (u128)1 << f.P) { q >>= 1; Q++; }
  if (q != 0 && msb128(q) + Q > emax(f)) {
    int toinf = rm == RNE || rm == RNA || (rm == RUP && !neg) || (rm == RDN && neg);
    r.bits = toinf ? inf_(f, neg) : enc(f, neg, expmax(f) - 1, fracmask(f));
    r.fl = OE | PE;
    return r;
  }
  r.fl = inexact ? PE : 0;
  if (E < emin(f)) {
    /* tininess after rounding: round to p bits, unbounded exponent */
    int Qu = E - (f.P - 1), i2;
    u128 qu = rnd_at(m, e, sticky, Qu, rm, neg, &i2);
    int tiny = !(qu == (u128)1 << f.P && E == emin(f) - 1);
    if (tiny && inexact) r.fl |= UE;
  }
  if (q < (u128)1 << (f.P - 1)) r.bits = enc(f, neg, 0, (uint64_t)q);
  else r.bits = enc(f, neg, (uint64_t)(Q + (f.P - 1) + bias(f)), (uint64_t)q - (1ULL << (f.P - 1)));
  return r;
}

static res_t mk(uint64_t bits, unsigned fl) { res_t r = {bits, fl}; return r; }
static res_t invalid(fmt_t f) { return mk(defnan(f), IE); }

/* SDM Table 4-7: the first NaN operand, quieted; invalid iff some SNaN. */
static int nanprop(fmt_t f, int n, const uint64_t *ops, res_t *out) {
  int k = -1, s = 0;
  for (int i = 0; i < n; i++) {
    if (isnan_(f, ops[i]) && k < 0) k = i;
    if (issnan(f, ops[i])) s = 1;
  }
  if (k < 0) return 0;
  *out = mk(ops[k] | qbit(f), s ? IE : 0);
  return 1;
}

static unsigned den(fmt_t f, int n, const uint64_t *ops) {
  for (int i = 0; i < n; i++) if (issub(f, ops[i])) return DE;
  return 0;
}

static res_t soft_add(fmt_t f, int rm, uint64_t a, uint64_t b, int negb) {
  uint64_t ops[2] = {a, b};
  res_t r;
  if (nanprop(f, 2, ops, &r)) return r;
  if (negb) b ^= sbit(f);
  int sa = sgn(f, a), sb = sgn(f, b);
  if (isinf_(f, a) && isinf_(f, b)) return sa == sb ? mk(inf_(f, sa), 0) : invalid(f);
  if (isinf_(f, a)) return mk(inf_(f, sa), issub(f, b) ? DE : 0);
  if (isinf_(f, b)) return mk(inf_(f, sb), issub(f, a) ? DE : 0);
  unsigned d = den(f, 2, ops);
  if (iszero(f, a) && iszero(f, b)) return mk(zero_(f, sa == sb ? sa : rm == RDN), d);
  uint64_t ma = sig(f, a), mb = sig(f, b);
  int ea = qexp(f, a), eb = qexp(f, b);
  if (ea < eb || (ea == eb && ma < mb)) {
    uint64_t t = ma; ma = mb; mb = t;
    int te = ea; ea = eb; eb = te;
    int ts = sa; sa = sb; sb = ts;
  }
  /* now |a| >= |b| (when exponents are equal) or ea > eb */
  i128 S; int e, sticky = 0;
  if (mb == 0) { S = sa ? -(i128)ma : (i128)ma; e = ea; }
  else if (ea - eb <= 64) {
    i128 A = (i128)((u128)ma << (ea - eb)), B = (i128)mb;
    S = (sa ? -A : A) + (sb ? -B : B);
    e = eb;
  } else {
    /* |b| < 2^(eb + p) <= 2^(ea - 56): only a sticky contribution */
    i128 A = (i128)((u128)ma << 16);
    e = ea - 16;
    sticky = 1;
    S = sa == sb ? A : A - 1;
    if (sa) S = -S;
  }
  if (S == 0) return mk(zero_(f, rm == RDN), d);
  r = round_to(f, rm, S < 0, (u128)(S < 0 ? -S : S), e, sticky);
  r.fl |= d;
  return r;
}

static res_t soft_mul(fmt_t f, int rm, uint64_t a, uint64_t b) {
  uint64_t ops[2] = {a, b};
  res_t r;
  if (nanprop(f, 2, ops, &r)) return r;
  int s = sgn(f, a) ^ sgn(f, b);
  if (isinf_(f, a)) return iszero(f, b) ? invalid(f) : mk(inf_(f, s), issub(f, b) ? DE : 0);
  if (isinf_(f, b)) return iszero(f, a) ? invalid(f) : mk(inf_(f, s), issub(f, a) ? DE : 0);
  unsigned d = den(f, 2, ops);
  u128 m = (u128)sig(f, a) * sig(f, b);
  if (m == 0) return mk(zero_(f, s), d);
  r = round_to(f, rm, s, m, qexp(f, a) + qexp(f, b), 0);
  r.fl |= d;
  return r;
}

static res_t soft_div(fmt_t f, int rm, uint64_t a, uint64_t b) {
  uint64_t ops[2] = {a, b};
  res_t r;
  if (nanprop(f, 2, ops, &r)) return r;
  int s = sgn(f, a) ^ sgn(f, b);
  if (isinf_(f, a) && isinf_(f, b)) return invalid(f);
  if (isinf_(f, a)) return mk(inf_(f, s), issub(f, b) ? DE : 0);
  if (isinf_(f, b)) return mk(zero_(f, s), issub(f, a) ? DE : 0);
  if (iszero(f, b)) return iszero(f, a) ? invalid(f) : mk(inf_(f, s), ZE);
  unsigned d = den(f, 2, ops);
  uint64_t ma = sig(f, a), mb = sig(f, b);
  if (ma == 0) return mk(zero_(f, s), d);
  int k = f.P + 3 + (msb128(mb) + 1); /* quotient >= 2^(p+3) */
  u128 N = (u128)ma << k;
  u128 q = N / mb, rem = N % mb;
  r = round_to(f, rm, s, q, qexp(f, a) - qexp(f, b) - k, rem != 0);
  r.fl |= d;
  return r;
}

static uint64_t isqrt64(uint64_t n) { /* floor(sqrt(n)), bit by bit */
  uint64_t r = 0, bit = 1ULL << 62;
  while (bit > n) bit >>= 2;
  while (bit) {
    if (n >= r + bit) { n -= r + bit; r = (r >> 1) + bit; }
    else r >>= 1;
    bit >>= 2;
  }
  return r;
}

static res_t soft_sqrt(fmt_t f, int rm, uint64_t a) {
  res_t r;
  if (nanprop(f, 1, &a, &r)) return r;
  if (isinf_(f, a)) return sgn(f, a) ? invalid(f) : mk(a, 0);
  if (iszero(f, a)) return mk(a, 0);
  if (sgn(f, a)) return invalid(f);
  int e = qexp(f, a), s = 2 * (f.P + 4);
  if ((e - s) & 1) s++;
  uint64_t M = sig(f, a) << s; /* < 2^(p + 2p + 9) <= 2^42 */
  uint64_t q = isqrt64(M);
  r = round_to(f, rm, 0, q, (e - s) / 2, q * q != M);
  r.fl |= den(f, 1, &a);
  return r;
}

static res_t soft_convert(fmt_t src, fmt_t dst, int rm, uint64_t a) {
  if (isnan_(src, a)) {
    uint64_t m = frac(src, a);
    m = src.P <= dst.P ? m << (dst.P - src.P) : m >> (src.P - dst.P);
    return mk(enc(dst, sgn(src, a), expmax(dst), m | qbit(dst)), issnan(src, a) ? IE : 0);
  }
  if (isinf_(src, a)) return mk(inf_(dst, sgn(src, a)), 0);
  if (iszero(src, a)) return mk(zero_(dst, sgn(src, a)), 0);
  res_t r = round_to(dst, rm, sgn(src, a), sig(src, a), qexp(src, a), 0);
  r.fl |= issub(src, a) ? DE : 0;
  return r;
}

static int arity(int op) { return op <= DIV || (op >= MIN && op <= UNORD) ? 2 : 1; }
/* The rounding mode is ignored. */
static int rmfree(int op) { return op >= MIN; }
/* The result is a floating-point value (not a comparison or a class). */
static int fltres(int op) { return op <= MAX || op == NEG || op == ABS; }

/* Comparison by integer keys: the encodings of the non-NaN values of a
 * format, read as sign-magnitude integers, are ordered as the values,
 * except that both zeros are 0.  Returns -1, 0, 1, or 2 for unordered. */
static int soft_cmp(fmt_t f, uint64_t a, uint64_t b) {
  if (isnan_(f, a) || isnan_(f, b)) return 2;
  int64_t ka = (int64_t)(a & ~sbit(f)), kb = (int64_t)(b & ~sbit(f));
  if (sgn(f, a)) ka = -ka;
  if (sgn(f, b)) kb = -kb;
  return ka < kb ? -1 : ka > kb;
}
static unsigned cmp_rflags(int c) { return c == 2 ? 0x45 : c < 0 ? 0x01 : c == 0 ? 0x40 : 0; }

/* min, max, the comparisons; cls, neg, abs. */
static res_t soft_misc(fmt_t f, int op, uint64_t a, uint64_t b) {
  int anynan = isnan_(f, a) || isnan_(f, b), anysnan = issnan(f, a) || issnan(f, b);
  unsigned d = !anynan && (issub(f, a) || issub(f, b)) ? DE : 0;
  unsigned qie = anysnan ? IE : 0, sie = anynan ? IE : 0; /* quiet, signalling */
  int c = soft_cmp(f, a, b);
  switch (op) {
    case MIN: return mk(c == -1 ? a : b, sie | d);
    case MAX: return mk(c == 1 ? a : b, sie | d);
    case UCOMI: return mk(cmp_rflags(c), qie | d);
    case COMI: return mk(cmp_rflags(c), sie | d);
    case EQ: return mk(c == 0, qie | d);
    case LT: return mk(c == -1, sie | d);
    case LE: return mk(c == -1 || c == 0, sie | d);
    case UNORD: return mk(c == 2, qie | d);
    case CLS:
      return mk(iszero(f, a) ? 0 : issub(f, a) ? 1 : isinf_(f, a) ? 3 : issnan(f, a) ? 5
                : isnan_(f, a) ? 4 : 2, 0);
    case NEG: return mk(a ^ sbit(f), 0);
    default: return mk(a & ~sbit(f), 0);
  }
}

/* Oracle A.  For binary ops x = a << 16 | b. */
static res_t soft(fmt_t f, int op, int rm, uint64_t x) {
  uint64_t a = x >> 16 & 0xffff, b = x & 0xffff;
  switch (op) {
    case ADD: return soft_add(f, rm, a, b, 0);
    case SUB: return soft_add(f, rm, a, b, 1);
    case MUL: return soft_mul(f, rm, a, b);
    case DIV: return soft_div(f, rm, a, b);
    case SQRT: return soft_sqrt(f, rm, x);
    case CVT32: return soft_convert(f, F32, rm, x);
    case CVT64: return soft_convert(f, F64, rm, x);
    case FROM32: return soft_convert(F32, f, rm, x);
    case FROM64: return soft_convert(F64, f, rm, x);
    default: return arity(op) == 2 ? soft_misc(f, op, a, b) : soft_misc(f, op, x, 0);
  }
}

/* ------------------------------------------------------------------ */
/* Oracle B: host instructions.                                        */

static int have_f16c, have_bf16;

static void detect_cpu(void) {
  unsigned a, b, c, d;
  if (__get_cpuid(1, &a, &b, &c, &d)) have_f16c = (c >> 29) & 1 && (c >> 28) & 1;
  const char *no = getenv("HALF_ORACLE_NO_F16C");
  if (no && *no && strcmp(no, "0")) have_f16c = 0;
  if (__get_cpuid_count(7, 0, &a, &b, &c, &d)) {
    int vl = (b >> 31) & 1, f = (b >> 16) & 1;
    if (__get_cpuid_count(7, 1, &a, &b, &c, &d)) have_bf16 = vl && f && ((a >> 5) & 1);
  }
}

static unsigned getcsr(void) { unsigned m; __asm__ volatile("stmxcsr %0" : "=m"(m)); return m; }
static void setcsr(unsigned m) { __asm__ volatile("ldmxcsr %0" : : "m"(m)); }
/* Masked, no FTZ/DAZ, rounding control rc, sticky flags cleared. */
static void env(int rc) { setcsr(0x1F80u | (unsigned)rc << 13); }
static unsigned flags(void) { return getcsr() & 0x3F; }
static int hw_rc(int rm) { return rm == RNE ? 0 : rm == RDN ? 1 : rm == RUP ? 2 : 3; }

static uint32_t f32op(int op, uint32_t a, uint32_t b) {
  float x, y;
  memcpy(&x, &a, 4); memcpy(&y, &b, 4);
  switch (op) {
    case ADD: __asm__ volatile("addss %1, %0" : "+x"(x) : "x"(y)); break;
    case SUB: __asm__ volatile("subss %1, %0" : "+x"(x) : "x"(y)); break;
    case MUL: __asm__ volatile("mulss %1, %0" : "+x"(x) : "x"(y)); break;
    case DIV: __asm__ volatile("divss %1, %0" : "+x"(x) : "x"(y)); break;
    default: __asm__ volatile("sqrtss %0, %0" : "+x"(x)); break;
  }
  memcpy(&a, &x, 4);
  return a;
}
static uint64_t cvtss2sd(uint32_t a) {
  float x; double y; uint64_t r;
  memcpy(&x, &a, 4);
  __asm__ volatile("cvtss2sd %1, %0" : "=x"(y) : "x"(x));
  memcpy(&r, &y, 8);
  return r;
}
static uint32_t cvtsd2ss(uint64_t a) {
  double x; float y; uint32_t r;
  memcpy(&x, &a, 8);
  __asm__ volatile("cvtsd2ss %1, %0" : "=x"(y) : "x"(x));
  memcpy(&r, &y, 4);
  return r;
}
static uint32_t h2s(uint16_t h) {
  uint32_t v = h, r;
  __asm__ volatile("vmovd %1, %%xmm1\n\tvcvtph2ps %%xmm1, %%xmm1\n\tvmovd %%xmm1, %0"
                   : "=r"(r) : "r"(v) : "xmm1");
  return r;
}
static uint16_t s2h(uint32_t s, int rc) {
  uint32_t r;
#define S2H(imm) __asm__ volatile("vmovd %1, %%xmm1\n\tvcvtps2ph $" #imm ", %%xmm1, %%xmm1\n\tvmovd %%xmm1, %0" \
                                  : "=r"(r) : "r"(s) : "xmm1")
  switch (rc) { case 0: S2H(0); break; case 1: S2H(1); break; case 2: S2H(2); break; default: S2H(3); }
#undef S2H
  return (uint16_t)r;
}
static uint16_t s2bf(uint32_t s) {
  uint32_t r;
  __asm__ volatile("vmovd %1, %%xmm1\n\tvcvtneps2bf16 %%xmm1, %%xmm1\n\tvmovd %%xmm1, %0"
                   : "=r"(r) : "r"(s) : "xmm1");
  return (uint16_t)r;
}

typedef struct { int valid; uint64_t bits; unsigned fl, mask; } hres_t;
static hres_t hnone(void) { hres_t h = {0, 0, 0, 0}; return h; }
static hres_t hmk(uint64_t bits, unsigned fl, unsigned mask) { hres_t h = {1, bits, fl, mask}; return h; }

static int f32_iszero(uint32_t r) { return (r & 0x7FFFFFFF) == 0; }
static int f32_issub(uint32_t r) { return (r & 0x7F800000) == 0 && (r & 0x7FFFFF) != 0; }
static int f32_isnan(uint32_t r) { return (r & 0x7F800000) == 0x7F800000 && (r & 0x7FFFFF) != 0; }

/* The binary32 instruction, rounded to odd: toward zero, low bit set when
 * inexact.  An exact zero is recomputed in the target mode for its sign. */
static uint32_t f32_odd(int op, uint32_t a, uint32_t b, int rc, unsigned *fl) {
  env(3);
  uint32_t r = f32op(op, a, b);
  *fl = flags();
  if (f32_iszero(r)) { env(rc); r = f32op(op, a, b); *fl = flags(); }
  else if (*fl & PE) r |= 1;
  return r;
}

static uint16_t bf_rne_bits(uint32_t r) { /* nearest-even, bit level */
  if (f32_isnan(r)) return (uint16_t)((r >> 16) | 0x40);
  return (uint16_t)((r + 0x7FFF + ((r >> 16) & 1)) >> 16);
}

static long bf16_hw_disagree; /* vcvtneps2bf16 vs the bit-level round */

/* Narrow binary32 bits r to bfloat16.  For nearest-even, r must be the
 * value rounded to odd at 24 bits; for a directed mode rc, r must be the
 * value rounded in the same direction, since the bfloat16 grid is a subset
 * of the binary32 grid at every magnitude, so that a second directed
 * rounding (a truncation of the low 16 bits, adjusted by sign) is exact. */
static uint16_t f32_to_bf16(uint32_t r, int rc) {
  uint16_t hi = (uint16_t)(r >> 16);
  if (f32_isnan(r)) return hi | 0x40;
  if (rc == 0) {
    uint16_t res = bf_rne_bits(r);
    if (have_bf16 && !f32_issub(r)) {
      unsigned saved = getcsr();
      env(0);
      uint16_t hres = s2bf(r);
      setcsr(saved);
      if (hres != res) __atomic_add_fetch(&bf16_hw_disagree, 1, __ATOMIC_RELAXED);
      res = hres;
    }
    return res;
  }
  if ((r & 0xFFFF) == 0 || (r & 0x7F800000) == 0x7F800000) return hi;
  int neg = r >> 31;
  return (rc == 2 && !neg) || (rc == 1 && neg) ? hi + 1 : hi;
}

static hres_t hw_half_op(fmt_t f, int op, int rm, uint64_t x) {
  if (rm == RNA || rm == ROD) return hnone();
  int rc = hw_rc(rm);
  unsigned saved = getcsr();
  hres_t h = hnone();
  uint16_t a = (uint16_t)(op <= DIV ? x >> 16 : x), b = (uint16_t)x;
  if (f.P == 11) { /* binary16 */
    if (!have_f16c) goto out;
    env(0);
    uint32_t fa = h2s(a), fb = h2s(b);
    unsigned fl1 = flags() & IE;
    unsigned fl2;
    uint32_t r = f32_odd(op, fa, fb, rc, &fl2);
    env(0);
    uint16_t res = s2h(r, rc);
    unsigned fl = ((fl1 | fl2) & (IE | ZE)) | (flags() & (OE | UE | PE));
    int anynan = isnan_(F16, a) || (op <= DIV && isnan_(F16, b));
    int anysub = issub(F16, a) || (op <= DIV && issub(F16, b));
    if (!(fl & (IE | ZE)) && !anynan && anysub) fl |= DE; /* SDM 4.9.2 */
    h = hmk(res, fl, 0x3F);
  } else { /* bfloat16 */
    uint32_t fa = (uint32_t)a << 16, fb = (uint32_t)b << 16;
    unsigned fl2;
    uint32_t r;
    if (rc == 0) r = f32_odd(op, fa, fb, 0, &fl2);
    else { env(rc); r = f32op(op, fa, fb); fl2 = flags(); }
    uint16_t res = f32_to_bf16(r, rc);
    h = hmk(res, fl2 & (IE | DE | ZE), IE | DE | ZE);
  }
out:
  setcsr(saved);
  return h;
}

/* Widen for the comparison instructions: vcvtph2ps for a binary16 number
 * (exact, no flags), the bits of a binary16 NaN (vcvtph2ps would quiet a
 * signalling one), the shift for bfloat16. */
static uint32_t widen_cmp(fmt_t f, uint16_t a) {
  if (f.P == 8) return (uint32_t)a << 16;
  if (isnan_(F16, a)) return (uint32_t)sgn(F16, a) << 31 | 0x7F800000u | (uint32_t)frac(F16, a) << 13;
  return h2s(a);
}

static uint32_t f32minmax(int op, uint32_t a, uint32_t b) {
  float x, y;
  memcpy(&x, &a, 4); memcpy(&y, &b, 4);
  if (op == MIN) __asm__ volatile("minss %1, %0" : "+x"(x) : "x"(y));
  else __asm__ volatile("maxss %1, %0" : "+x"(x) : "x"(y));
  memcpy(&a, &x, 4);
  return a;
}
/* ucomiss/comiss: the RFLAGS bits ZF, PF, CF of comparing a with b. */
static unsigned f32comi(int op, uint32_t a, uint32_t b) {
  float x, y;
  unsigned char z, p, c;
  memcpy(&x, &a, 4); memcpy(&y, &b, 4);
  if (op == UCOMI)
    __asm__ volatile("ucomiss %4, %3\n\tsetz %0\n\tsetp %1\n\tsetc %2"
                     : "=q"(z), "=q"(p), "=q"(c) : "x"(x), "x"(y) : "cc");
  else
    __asm__ volatile("comiss %4, %3\n\tsetz %0\n\tsetp %1\n\tsetc %2"
                     : "=q"(z), "=q"(p), "=q"(c) : "x"(x), "x"(y) : "cc");
  return (unsigned)z << 6 | (unsigned)p << 2 | c;
}
/* cmpss with predicate EQ_OQ (0), LT_OS (1), LE_OS (2) or UNORD_Q (3). */
static unsigned f32cmpss(int op, uint32_t a, uint32_t b) {
  float x, y;
  memcpy(&x, &a, 4); memcpy(&y, &b, 4);
  switch (op) {
    case EQ: __asm__ volatile("cmpss $0, %1, %0" : "+x"(x) : "x"(y)); break;
    case LT: __asm__ volatile("cmpss $1, %1, %0" : "+x"(x) : "x"(y)); break;
    case LE: __asm__ volatile("cmpss $2, %1, %0" : "+x"(x) : "x"(y)); break;
    default: __asm__ volatile("cmpss $3, %1, %0" : "+x"(x) : "x"(y)); break;
  }
  memcpy(&a, &x, 4);
  return a == 0xFFFFFFFFu ? 1 : a == 0 ? 0 : 2; /* 2: not a mask, a mismatch */
}

/* min, max, the comparisons, cls, neg, abs (no rounding). */
static hres_t hw_misc(fmt_t f, int op, uint64_t x) {
  int f16 = f.P == 11;
  if (f16 && !have_f16c) return hnone();
  unsigned saved = getcsr();
  hres_t h = hnone();
  uint16_t a = (uint16_t)(arity(op) == 2 ? x >> 16 : x), b = (uint16_t)x;
  env(0);
  if (arity(op) == 2) {
    uint32_t wa = widen_cmp(f, a), wb = widen_cmp(f, b);
    env(0);
    uint64_t res;
    if (op == MIN || op == MAX) {
      uint32_t r = f32minmax(op, wa, wb);
      res = r == wb ? b : r == wa ? a : 0x10000; /* 0x10000: neither operand */
    } else if (op == UCOMI || op == COMI) res = f32comi(op, wa, wb);
    else res = f32cmpss(op, wa, wb);
    unsigned fl = flags();
    if (f16 && !isnan_(F16, a) && !isnan_(F16, b) && (issub(F16, a) || issub(F16, b)))
      fl |= DE; /* binary16 subnormals are binary32 normals: by rule */
    h = hmk(res, fl, 0x3F);
  } else if (op == CLS) {
    /* the class from binary32 compares; signalling: the widening (binary16)
     * or cvtss2sd (bfloat16) raises invalid */
    uint32_t w = f16 ? h2s(a) : (uint32_t)a << 16;
    if (!f16) (void)cvtss2sd(w);
    unsigned ie = flags() & IE;
    float v, mn = f16 ? 0x1p-14f : 0x1p-126f;
    memcpy(&v, &w, 4);
    env(0);
    unsigned c = v != v ? (ie ? 5 : 4) : v == 0.0f ? 0
               : (v == __builtin_inff() || v == -__builtin_inff()) ? 3
               : __builtin_fabsf(v) < mn ? 1 : 2;
    h = hmk(c, 0, 0);
  } else { /* NEG, ABS */
    if (f16 && issnan(F16, a)) goto out;
    uint32_t w = f16 ? h2s(a) : (uint32_t)a << 16;
    float v;
    memcpy(&v, &w, 4);
    env(0);
    __asm__ volatile("" : "+x"(v)); /* keep the operation at run time */
    v = op == NEG ? -v : __builtin_fabsf(v);
    __asm__ volatile("" : "+x"(v));
    memcpy(&w, &v, 4);
    uint64_t res = f16 ? s2h(w, 0) : w >> 16;
    h = hmk(res, flags(), 0x3F);
  }
out:
  setcsr(saved);
  return h;
}

static hres_t hw(fmt_t f, int op, int rm, uint64_t x) {
  if (rmfree(op)) return hw_misc(f, op, x);
  if (op <= SQRT) return hw_half_op(f, op, rm, x);
  if (rm == RNA || rm == ROD) return hnone();
  int rc = hw_rc(rm);
  unsigned saved = getcsr();
  hres_t h = hnone();
  env(0);
  if (f.P == 11) {
    if (!have_f16c) goto out;
    uint16_t a = (uint16_t)x;
    switch (op) {
      case CVT32: case CVT64: {
        uint32_t s = h2s(a);
        uint64_t r = op == CVT32 ? s : cvtss2sd(s);
        unsigned fl = flags() & IE;
        if (issub(F16, a)) fl |= DE; /* the specification's convert rule (F16C raises no DE) */
        h = hmk(r, fl, 0x3F);
        break;
      }
      case FROM32:
        h = hmk(s2h((uint32_t)x, rc), 0, 0);
        h.fl = flags();
        h.mask = 0x3F;
        break;
      default: { /* from.f64: clamp into binary32's normal range, round to odd */
        uint64_t m = x & 0x7FFFFFFFFFFFFFFFULL, s = x & ~0x7FFFFFFFFFFFFFFFULL;
        unsigned be = (unsigned)(m >> 52), fl0 = 0;
        if (be == 0x7FF || m == 0) {
          uint32_t r = cvtsd2ss(x);
          fl0 = flags() & IE;
          env(0);
          h = hmk(s2h(r, rc), fl0, 0x3F);
          break;
        }
        if (be == 0) fl0 = DE; /* subnormal source */
        if (m < 0x3E10000000000000ULL) m = 0x3E10000000000000ULL;      /* 2^-30 */
        else if (m >= 0x4130000000000000ULL) m = 0x4130000000000000ULL; /* 2^20 */
        env(3);
        uint32_t r = cvtsd2ss(s | m);
        if (flags() & PE) r |= 1;
        env(0);
        uint16_t res = s2h(r, rc);
        h = hmk(res, fl0 | (flags() & (OE | UE | PE)), 0x3F);
        break;
      }
    }
  } else {
    switch (op) {
      case CVT32: case CVT64: {
        uint64_t d = cvtss2sd((uint32_t)x << 16);
        unsigned fl = flags();
        uint64_t r = op == CVT64 ? d : cvtsd2ss(d);
        h = hmk(r, fl & (IE | DE), 0x3F);
        break;
      }
      case FROM32: /* results only (bit-level, plus vcvtneps2bf16 for nearest-even) */
        h = hmk(f32_to_bf16((uint32_t)x, rc), 0, 0);
        break;
      default: { /* from.f64: cvtsd2ss, rounded to odd or in the same direction */
        uint32_t r;
        if (rc == 0) {
          env(3);
          r = cvtsd2ss(x);
          if ((flags() & PE) && !f32_isnan(r)) r |= 1;
        } else {
          env(rc);
          r = cvtsd2ss(x);
        }
        unsigned fl = flags();
        h = hmk(f32_to_bf16(r, rc), fl & (IE | DE), IE | DE);
        break;
      }
    }
  }
out:
  setcsr(saved);
  return h;
}

/* ------------------------------------------------------------------ */
/* Operand generation.                                                 */

static uint64_t splitmix(uint64_t *s) {
  uint64_t z = (*s += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

/* A random operand: uniform for the 16-bit formats; for binary32 and
 * binary64 sources (from.f32, from.f64) mostly near the destination's
 * range, often with low significand bits just at, below or above a
 * rounding boundary, plus some special values and uniform patterns. */
static uint64_t rand_operand(fmt_t f, int op, uint64_t *s) {
  uint64_t r = splitmix(s);
  if (arity(op) == 2) return r & 0xFFFFFFFF;
  if (op != FROM32 && op != FROM64) return r & 0xFFFF;
  fmt_t S = op == FROM32 ? F32 : F64;
  int fb = S.P - 1;
  uint64_t sb = sbit(S), r2 = splitmix(s);
  switch (r2 & 7) {
    case 0: return r & (sb | (sb - 1)); /* uniform */
    case 1: { /* special or near-special */
      uint64_t sp[] = {0, 1, fracmask(S), fracmask(S) + 1, inf_(S, 0), inf_(S, 0) | 1,
                       inf_(S, 0) | qbit(S), inf_(S, 0) | (qbit(S) >> 1), sb - 1, inf_(S, 0) - 1,
                       enc(S, 0, (uint64_t)bias(S), 0)};
      return sp[(r >> 8) % (sizeof sp / sizeof sp[0])] ^ (r & sb);
    }
    default: {
      int lo = bias(S) + emin(f) - f.P - 4, hi = bias(S) + emax(f) + 2;
      if (lo < 0) lo = 0;
      uint64_t be = (uint64_t)lo + (r2 >> 8) % (uint64_t)(hi - lo + 1);
      uint64_t m = r & fracmask(S);
      int cut = fb - (f.P - 1) - (int)((r2 >> 40) % 12); /* a low-bit pattern near a boundary */
      if (cut > 0 && (r2 >> 4 & 3)) {
        uint64_t low = (1ULL << cut) - 1;
        uint64_t pat[3] = {1ULL << (cut - 1), (1ULL << (cut - 1)) - 1, (1ULL << (cut - 1)) + 1};
        m = (m & ~low) | (pat[(r2 >> 6) % 3] & low);
      }
      return (r & sb) | be << fb | m;
    }
  }
}

/* Special values of a 16-bit format: zeros, subnormal and normal
 * boundaries, one and its neighbours, the largest finite values,
 * infinities, quiet and signalling NaNs with several payloads. */
static int edge_values(fmt_t f, uint64_t *out) {
  int n = 0;
  uint64_t fm = fracmask(f), q = qbit(f);
  unsigned em = expmax(f), b = (unsigned)bias(f);
  uint64_t pos[] = {
    0, 1, 2, 3, fm >> 1, (fm >> 1) + 1, fm - 1, fm,          /* zero, subnormals */
    enc(f, 0, 1, 0), enc(f, 0, 1, 1), enc(f, 0, 1, fm), enc(f, 0, 2, 0),
    enc(f, 0, b - 1, 0), enc(f, 0, b - 1, fm), enc(f, 0, b, 0), enc(f, 0, b, 1),
    enc(f, 0, b, q), enc(f, 0, b + 1, 0), enc(f, 0, b + 1, q | 1), enc(f, 0, b - 2, fm),
    enc(f, 0, (b + 1) / 2, 3), enc(f, 0, b + (unsigned)f.P, 1),
    enc(f, 0, em - 1, 0), enc(f, 0, em - 1, fm - 1), enc(f, 0, em - 1, fm), /* max */
    enc(f, 0, em, 0),                                                      /* inf */
    enc(f, 0, em, q), enc(f, 0, em, q | 1), enc(f, 0, em, fm),             /* QNaN */
    enc(f, 0, em, 1), enc(f, 0, em, q - 1), enc(f, 0, em, q >> 1),         /* SNaN */
  };
  for (unsigned i = 0; i < sizeof pos / sizeof pos[0]; i++) {
    out[n++] = pos[i];
    out[n++] = pos[i] | sbit(f);
  }
  return n;
}

/* ------------------------------------------------------------------ */

static int parse_fmt(const char *s, fmt_t *f) {
  if (!strcmp(s, "f16")) { *f = F16; return 1; }
  if (!strcmp(s, "bf16")) { *f = BF16; return 1; }
  return 0;
}
static int parse_op(const char *s) {
  static const char *names[] = {"add", "sub", "mul", "div", "sqrt", "cvt.f32", "cvt.f64", "from.f32", "from.f64",
                                "min", "max", "ucomi", "comi", "eq", "lt", "le", "unordered", "cls", "neg", "abs"};
  for (int i = 0; i < NOPS; i++) if (!strcmp(s, names[i])) return i;
  return -1;
}
static int parse_rm(const char *s) {
  static const char *names[] = {"rne", "rdn", "rup", "rtz", "rna", "rod"};
  for (int i = 0; i < 6; i++) if (!strcmp(s, names[i])) return i;
  return -1;
}
static uint64_t hex(const char *s) { return strtoull(s, NULL, 16); }

static void put_u64(unsigned char *p, uint64_t v) { for (int i = 0; i < 8; i++) p[i] = (unsigned char)(v >> (8 * i)); }

typedef struct {
  fmt_t f; int op, rm, random;
  uint64_t start, count, seed;
  long checked, skipped, failures;
} job_t;

/* Fault injection for `selfcheck` (scripts/fault-injection.sh): a broken
 * variant of oracle A, which the comparison with B must detect. */
static const char *fault = "none";

static res_t soft_faulty(fmt_t f, int op, int rm, uint64_t x) {
  fmt_t d = op == CVT32 ? F32 : op == CVT64 ? F64 : f;
  if (!strcmp(fault, "swap") && arity(op) == 2) x = (x & 0xFFFF) << 16 | (x >> 16 & 0xFFFF);
  res_t r = soft(f, op, rm, x);
  /* For a comparison or a class, only swap and flag apply. */
  if (!fltres(op)) { if (!strcmp(fault, "flag")) r.fl ^= PE; return r; }
  if (!strcmp(fault, "ulp") && !isnan_(d, r.bits) && !isinf_(d, r.bits) && !iszero(d, r.bits)) r.bits++;
  /* a wrong payload: keep sign and quiet bit, and keep it a NaN */
  if (!strcmp(fault, "nan") && isnan_(d, r.bits)) r.bits ^= isnan_(d, r.bits ^ 1) ? 1 : 2;
  if (!strcmp(fault, "flag")) r.fl ^= PE;
  if (!strcmp(fault, "zerosign") && iszero(d, r.bits)) r.bits ^= sbit(d);
  return r;
}

static pthread_mutex_t print_lock = PTHREAD_MUTEX_INITIALIZER;
static long printed;

static void *selfcheck_worker(void *arg) {
  job_t *j = arg;
  uint64_t s = j->seed;
  for (uint64_t k = 0; k < j->count; k++) {
    uint64_t x = j->random ? rand_operand(j->f, j->op, &s) : j->start + k;
    hres_t h = hw(j->f, j->op, j->rm, x);
    if (!h.valid) { j->skipped++; continue; }
    res_t a = soft_faulty(j->f, j->op, j->rm, x);
    j->checked++;
    if (a.bits != h.bits || (a.fl & h.mask) != (h.fl & h.mask)) {
      j->failures++;
      pthread_mutex_lock(&print_lock);
      if (printed++ < 20)
        printf("MISMATCH x=%llx: soft %llx flags=%02x, hw %llx flags=%02x (mask %02x)\n",
               (unsigned long long)x, (unsigned long long)a.bits, a.fl,
               (unsigned long long)h.bits, h.fl, h.mask);
      pthread_mutex_unlock(&print_lock);
    }
  }
  return NULL;
}

int main(int argc, char **argv) {
  detect_cpu();
  if (argc >= 3 && !strcmp(argv[argc - 2], "--fault")) {
    fault = argv[argc - 1]; argc -= 2;
    static const char *const known[] = {"none", "swap", "ulp", "nan", "flag", "zerosign"};
    int ok = 0;
    for (size_t i = 0; i < sizeof known / sizeof known[0]; i++) ok |= !strcmp(fault, known[i]);
    if (!ok) { fprintf(stderr, "unknown fault %s\n", fault); return 2; }
  }
  if (argc >= 2 && !strcmp(argv[1], "cpu")) {
    char model[256] = "unknown";
    FILE *c = fopen("/proc/cpuinfo", "r");
    if (c) {
      char line[512];
      while (fgets(line, sizeof line, c))
        if (!strncmp(line, "model name", 10)) {
          char *p = strchr(line, ':');
          if (p) { snprintf(model, sizeof model, "%s", p + 2); model[strcspn(model, "\n")] = 0; }
          break;
        }
      fclose(c);
    }
    printf("C f16c=%d avx512bf16=%d %s\n", have_f16c, have_bf16, model);
    return 0;
  }
  fmt_t f;
  int op, rm;
  if (argc < 5 || !parse_fmt(argv[2], &f) || (op = parse_op(argv[3])) < 0 || (rm = parse_rm(argv[4])) < 0) {
    fprintf(stderr, "usage: see the header of tests/half/half_oracle.c\n");
    return 2;
  }
  const char *cmd = argv[1];
  if (!strcmp(cmd, "stream") && argc == 7) {
    if (op == CVT32 || op == CVT64 || op == FROM64) { fprintf(stderr, "stream: 16-bit results only\n"); return 2; }
    uint64_t start = hex(argv[5]), count = hex(argv[6]);
    static unsigned char buf[1 << 16];
    size_t n = 0;
    for (uint64_t k = 0; k < count; k++) {
      res_t r = soft(f, op, rm, start + k);
      uint32_t v = (uint32_t)r.bits | r.fl << 16;
      memcpy(buf + n, &v, 4);
      n += 4;
      if (n == sizeof buf) { if (fwrite(buf, 1, n, stdout) != n) return 3; n = 0; }
    }
    if (n && fwrite(buf, 1, n, stdout) != n) return 3;
    return 0;
  }
  if (!strcmp(cmd, "list") && argc >= 6) {
    uint64_t xs_edge[128];
    int ne = 0;
    uint64_t start = 0, count = 0, seed = 0;
    int mode; /* 0 range, 1 random, 2 edge */
    if (!strcmp(argv[5], "range") && argc == 8) { mode = 0; start = hex(argv[6]); count = hex(argv[7]); }
    else if (!strcmp(argv[5], "random") && argc == 8) { mode = 1; seed = hex(argv[6]); count = hex(argv[7]); }
    else if (!strcmp(argv[5], "edge") && argc == 6) {
      mode = 2;
      if (op == FROM32 || op == FROM64) { fprintf(stderr, "list edge: 16-bit sources only\n"); return 2; }
      ne = edge_values(f, xs_edge);
      count = arity(op) == 2 ? (uint64_t)ne * ne : (uint64_t)ne;
    } else { fprintf(stderr, "list: bad arguments\n"); return 2; }
    static unsigned char buf[24 * 2730];
    size_t n = 0;
    for (uint64_t k = 0; k < count; k++) {
      uint64_t x = mode == 0 ? start + k : mode == 1 ? rand_operand(f, op, &seed)
                 : arity(op) == 2 ? xs_edge[k / ne] << 16 | xs_edge[k % ne] : xs_edge[k];
      res_t r = soft(f, op, rm, x);
      put_u64(buf + n, x); put_u64(buf + n + 8, r.bits); put_u64(buf + n + 16, r.fl);
      n += 24;
      if (n == sizeof buf) { if (fwrite(buf, 1, n, stdout) != n) return 3; n = 0; }
    }
    if (n && fwrite(buf, 1, n, stdout) != n) return 3;
    return 0;
  }
  if (!strcmp(cmd, "selfcheck") && argc >= 7) {
    int random = !strcmp(argv[5], "random");
    uint64_t start = random ? 0 : hex(argv[5]);
    uint64_t seed = random ? hex(argv[6]) : 0;
    uint64_t count = hex(argv[random ? 7 : 6]);
    int ai = random ? 8 : 7;
    int nt = argc > ai ? atoi(argv[ai]) : 1;
    if (nt < 1) nt = 1;
    if (nt > 512) nt = 512;
    if (f.P == 11 && !have_f16c) {
      printf("SKIP selfcheck %s %s %s: no F16C, so no hardware oracle for binary16\n", argv[2], argv[3], argv[4]);
      return fflush(stdout) ? 3 : 77;
    }
    job_t jobs[512];
    pthread_t th[512];
    uint64_t per = (count + nt - 1) / nt;
    for (int t = 0; t < nt; t++) {
      uint64_t st = (uint64_t)t * per;
      uint64_t c = st >= count ? 0 : (count - st < per ? count - st : per);
      job_t j = {f, op, rm, random, start + st, c, seed + (uint64_t)t * 0x632BE59BD9B4E019ULL, 0, 0, 0};
      jobs[t] = j;
      if (pthread_create(&th[t], NULL, selfcheck_worker, &jobs[t])) {
        fprintf(stderr, "pthread_create failed\n");
        return 3;
      }
    }
    long checked = 0, skipped = 0, failures = 0;
    for (int t = 0; t < nt; t++) {
      pthread_join(th[t], NULL);
      checked += jobs[t].checked; skipped += jobs[t].skipped; failures += jobs[t].failures;
    }
    printf("TOTAL SELFCHECK %s %s %s checked=%ld skipped=%ld failures=%ld bf16hw-vs-bits=%ld f16c=%d avx512bf16=%d\n",
           argv[2], argv[3], argv[4], checked, skipped, failures, bf16_hw_disagree, have_f16c, have_bf16);
    if (fflush(stdout)) return 3;
    if (checked == 0) return 4;
    return failures || bf16_hw_disagree ? 1 : 0;
  }
  if (!strcmp(cmd, "eval") && argc >= 6) {
    uint64_t x = hex(argv[5]);
    if (arity(op) == 2) x = (x & 0xFFFF) << 16 | (argc > 6 ? hex(argv[6]) & 0xFFFF : 0);
    res_t a = soft(f, op, rm, x);
    hres_t h = hw(f, op, rm, x);
    printf("A %llx %02x B ", (unsigned long long)a.bits, a.fl);
    if (h.valid) printf("%llx %02x %02x\n", (unsigned long long)h.bits, h.fl, h.mask);
    else printf("none\n");
    return 0;
  }
  fprintf(stderr, "unknown command or bad arguments\n");
  return 2;
}
