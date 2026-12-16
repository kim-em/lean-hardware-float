/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE. */

/* x87 observation driver for milestone 20d (PLAN.md, x87 extended: the
 * control word and unmasked exceptions; Testing 11).  Runs the stubs of
 * obs.S under an arbitrary control word, including unmasked exceptions,
 * and writes plain-text reports of the raw results.  The hardware is a
 * black-box oracle here: nothing is compared, the analysis is
 * scripts/x87-observe-analyze.py.
 *
 * Unmasked exceptions.  An unmasked x87 exception is pending after the
 * instruction and is delivered as SIGFPE at the next waiting instruction:
 * the stub's `fwait`, after it has stored the status word (fnstsw), RFLAGS
 * and the fxsave image, none of which wait.  The SIGFPE handler copies the
 * x87 state of the signal context (uc_mcontext.fpregs, the fxsave layout:
 * status word, abridged tag word, ST(0)..ST(7)), the si_code and the
 * opcode byte at the faulting RIP, and leaves with siglongjmp (sigsetjmp
 * with the signal mask saved, so SIGFPE is unblocked again); the driver
 * then runs fninit and fldcw 0x037F, so every case starts clean and the
 * handler cannot loop.  A fault anywhere but at the stub's fwait (opcode
 * 0x9B) is reported as such.
 *
 * Every stub fills the eight physical registers with a sentinel (a
 * signalling NaN, which no x87 instruction writes) before loading its
 * operands, and the memory destination is prefilled with a sentinel of
 * its width (a signalling NaN for m32fp/m64fp/m80fp, 0x5A5A... for the
 * integers), so an unwritten destination is seen.
 *
 * Usage:  x87-obs <command> [args]
 *   cpu                      the CPU line
 *   run <op> <cw> <a> [<b>]  one stub (a: m80 as 20 hex digits or
 *                            SSSS:MMMMMMMMMMMMMMMM; b: hex in its width)
 *   pc [scale] | pcb [scale] | other | unmasked | c1 | cwseq
 *                            the observation programs (reports on stdout);
 *                            pcb: the pc cases just below 2^-16382
 *
 * Report lines (the observation programs other than `pc`, and `run`):
 *   <op> cw=<cw> a=<a> b=<b> sw=<fnstsw at once> fault=<0|1> at=<opcode
 *   byte at the fault, or -> code=<si_code or -> img=<stub|ctx> fsw=<image
 *   status word> top=<TOP> ftw=<abridged tag> R7=<> R6=<> mem=<memory
 *   destination, or -> rfl=<RFLAGS & 0x8d5> same=<1 if the stub's fxsave
 *   image and the signal context agree, - without fault>
 * `pc` lines:  <op> <cw> <a> <b> <dest> <sw>
 * All numbers hexadecimal; 80-bit values as SSSS:MMMMMMMMMMMMMMMM.
 */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/utsname.h>
#include <ucontext.h>

typedef void (*stub_t)(const void *, void *, uint32_t, uint16_t *);

/* dest: 6 or 7 = physical register R6/R7; -2, -4, -8, -10 = memory of that
 * width; 0 = none (comparisons).  nreg: register operands loaded (b then a
 * for 2).  bw: width of b at in+16 (0: none; 10 for the register forms). */
#define ARITHS(X, n)                                                          \
  X(n##_st0i, 2, 10, 6) X(n##_sti0, 2, 10, 7) X(n##p, 2, 10, 7)               \
  X(n##_m32, 1, 4, 7) X(n##_m64, 1, 8, 7) X(n##_mi16, 1, 2, 7) X(n##_mi32, 1, 4, 7)
#define STUBS(X)                                                              \
  ARITHS(X, fadd) ARITHS(X, fmul) ARITHS(X, fsub) ARITHS(X, fsubr)            \
  ARITHS(X, fdiv) ARITHS(X, fdivr)                                            \
  X(fsqrt, 1, 0, 7) X(fchs, 1, 0, 7) X(fabs, 1, 0, 7) X(fxam, 1, 0, 7)        \
  X(ftst, 1, 0, 7) X(frndint, 1, 0, 7)                                        \
  X(fcom_st1, 2, 10, 0) X(fcomp_st1, 2, 10, 0) X(fcompp, 2, 10, 0)            \
  X(fucom_st1, 2, 10, 0) X(fucompp, 2, 10, 0)                                 \
  X(fcom_m32, 1, 4, 0) X(fcom_m64, 1, 8, 0)                                   \
  X(fcomi, 2, 10, 0) X(fcomip, 2, 10, 0) X(fucomi, 2, 10, 0) X(fucomip, 2, 10, 0) \
  X(fld32, 0, 4, 7) X(fld64, 0, 8, 7) X(fld80, 0, 10, 7)                      \
  X(fild16, 0, 2, 7) X(fild32, 0, 4, 7) X(fild64, 0, 8, 7)                    \
  X(fst32, 1, 0, -4) X(fstp32, 1, 0, -4) X(fst64, 1, 0, -8) X(fstp64, 1, 0, -8) \
  X(fstp80, 1, 0, -10)                                                        \
  X(fist16, 1, 0, -2) X(fist32, 1, 0, -4)                                     \
  X(fistp16, 1, 0, -2) X(fistp32, 1, 0, -4) X(fistp64, 1, 0, -8)              \
  X(fisttp16, 1, 0, -2) X(fisttp32, 1, 0, -4) X(fisttp64, 1, 0, -8)

#define DECL(n, r, b, d) extern void obs_##n(const void *, void *, uint32_t, uint16_t *);
STUBS(DECL)
struct stub { const char *name; stub_t fn; int nreg, bw, dest; };
#define ENT(n, r, b, d) { #n, obs_##n, r, b, d },
static const struct stub stubs[] = { STUBS(ENT) };
#define NSTUBS (sizeof stubs / sizeof stubs[0])

static const struct stub *find(const char *name) {
  for (size_t i = 0; i < NSTUBS; i++) if (strcmp(stubs[i].name, name) == 0) return &stubs[i];
  return NULL;
}

/* 80-bit values */
typedef struct { uint64_t m; uint16_t se; } x80;
static x80 X(uint16_t se, uint64_t m) { x80 r = { m, se }; return r; }
/* sign, unbiased exponent of the leading bit, 64-bit significand with the
 * top bit set; below the normal range the significand is shifted right
 * (truncated) to the denormal encoding. */
static x80 mk(int s, int e, uint64_t m) {
  int be = e + 16383;
  if (be >= 32767) return X((uint16_t)(s << 15 | 0x7fff), 0x8000000000000000ull);
  if (be >= 1) return X((uint16_t)(s << 15 | be), m);
  int sh = 1 - be;
  return X((uint16_t)(s << 15), sh >= 64 ? 0 : m >> sh);
}

static const uint8_t SENT80[10] = { 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xff, 0x7f };

struct result {
  uint16_t sw;          /* fnstsw at once after the instruction */
  int fault, at, code;  /* SIGFPE, opcode byte at RIP, si_code */
  int same;             /* stub image == context image (-1 without fault) */
  uint8_t img[512];     /* fxsave image: context on fault, else the stub's */
  uint8_t mem[16];
  uint64_t rflags;
};

static sigjmp_buf jb;
static volatile sig_atomic_t in_stub;
static uint8_t ctx_img[512];
static volatile int ctx_code, ctx_at;

static void on_fpe(int sig, siginfo_t *si, void *ucv) {
  (void)sig;
  ucontext_t *uc = ucv;
  if (!in_stub) { signal(SIGFPE, SIG_DFL); raise(SIGFPE); return; }
  memcpy(ctx_img, uc->uc_mcontext.fpregs, 512);
  ctx_code = si->si_code;
  ctx_at = *(const uint8_t *)uc->uc_mcontext.gregs[REG_RIP];
  in_stub = 0;
  siglongjmp(jb, 1);
}

static void install(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_fpe;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGFPE, &sa, NULL);
}

static void memsent(uint8_t *m, int w) {
  memset(m, 0, 16);
  switch (w) {
  case 2: m[0] = 0x5a; m[1] = 0x5a; break;
  case 4: { uint32_t v = 0x7f8a5a5au; memcpy(m, &v, 4); } break;   /* m32 sNaN */
  case 8: { uint64_t v = 0x7ff5a5a5a5a5a5a5ull; memcpy(m, &v, 8);
            if (0) {} } break;                                      /* m64 sNaN; m64int 0x7ff5... */
  case 10: memcpy(m, SENT80, 10); break;
  }
}

/* For the integer stores of 64 bits the sNaN pattern is also used; it is
 * 0x7FF5A5A5A5A5A5A5 as an integer, which no case here produces. */
static void run(const struct stub *s, uint32_t cw, x80 a, const uint8_t b[16], struct result *r) {
  static uint8_t in[64] __attribute__((aligned(64)));
  static uint8_t out[1024] __attribute__((aligned(64)));
  memset(in, 0, sizeof in);
  memcpy(in, &a.m, 8); memcpy(in + 8, &a.se, 2);
  memcpy(in + 16, b, 16);
  memcpy(in + 32, SENT80, 10);
  memset(out, 0, sizeof out);
  memsent(out, s->dest < 0 ? -s->dest : 0);
  memset(out + 32, 0xee, 512);
  memset(r, 0, sizeof *r);
  static volatile uint16_t sw;
  sw = 0xeeee;
  r->same = -1; r->at = -1; r->code = -1;
  if (sigsetjmp(jb, 1) == 0) {
    in_stub = 1;
    s->fn(in, out, cw, (uint16_t *)&sw);
    in_stub = 0;
    memcpy(r->img, out + 32, 512);
  } else {
    static const uint16_t dflt = 0x037f;
    __asm__ volatile("fninit; fldcw %0" : : "m"(dflt));
    r->fault = 1; r->at = ctx_at; r->code = ctx_code;
    memcpy(r->img, ctx_img, 512);
    /* the stub's own fxsave image, taken before fwait: compare the status
     * word, the abridged tag and the eight registers */
    int same = 1;
    if (memcmp(out + 32 + 2, ctx_img + 2, 2) || out[32 + 4] != ctx_img[4]) same = 0;
    for (int i = 0; i < 8; i++) if (memcmp(out + 32 + 32 + 16 * i, ctx_img + 32 + 16 * i, 10)) same = 0;
    r->same = same;
  }
  r->sw = sw;
  memcpy(r->mem, out, 16);
  memcpy(&r->rflags, out + 16, 8);
}

static uint16_t img_fsw(const struct result *r) { uint16_t v; memcpy(&v, r->img + 2, 2); return v; }
/* Physical register k from the image (ST(i) = R[(TOP + i) & 7]). */
static x80 phys(const struct result *r, int k) {
  int top = (img_fsw(r) >> 11) & 7;
  int i = (k - top) & 7;
  x80 v; memcpy(&v.m, r->img + 32 + 16 * i, 8); memcpy(&v.se, r->img + 32 + 16 * i + 8, 2);
  return v;
}

static void px(FILE *f, x80 v) { fprintf(f, "%04x:%016llx", v.se, (unsigned long long)v.m); }
static void pb(FILE *f, const uint8_t *b, int w) {
  if (w == 10) { x80 v; memcpy(&v.m, b, 8); memcpy(&v.se, b + 8, 2); px(f, v); return; }
  if (w == 0) { fprintf(f, "-"); return; }
  for (int k = w - 1; k >= 0; k--) fprintf(f, "%02x", b[k]);
}

static void report(FILE *f, const struct stub *s, uint32_t cw, x80 a, const uint8_t b[16], const struct result *r) {
  fprintf(f, "%s cw=%04x a=", s->name, cw);
  if (s->nreg) px(f, a); else fprintf(f, "-");
  fprintf(f, " b=");
  pb(f, b, s->bw);
  fprintf(f, " sw=%04x fault=%d at=", r->sw, r->fault);
  if (r->fault) fprintf(f, "%02x code=%d img=ctx", r->at, r->code); else fprintf(f, "- code=- img=stub");
  uint16_t fsw = img_fsw(r);
  fprintf(f, " fsw=%04x top=%d ftw=%02x R7=", fsw, (fsw >> 11) & 7, r->img[4]);
  px(f, phys(r, 7)); fprintf(f, " R6="); px(f, phys(r, 6));
  fprintf(f, " mem=");
  if (s->dest < 0) pb(f, r->mem, -s->dest); else fprintf(f, "-");
  fprintf(f, " rfl=%03llx same=", (unsigned long long)(r->rflags & 0x8d5));
  if (r->same < 0) fprintf(f, "-\n"); else fprintf(f, "%d\n", r->same);
}

static void cpu_line(FILE *f) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  char vendor[13] = {0}, model[49] = {0};
  __get_cpuid(0, &a, &b, &c, &d);
  memcpy(vendor, &b, 4); memcpy(vendor + 4, &d, 4); memcpy(vendor + 8, &c, 4);
  __get_cpuid(1, &a, &b, &c, &d);
  unsigned fam = (a >> 8) & 0xf, mod = (a >> 4) & 0xf, step = a & 0xf;
  if (fam == 0xf) fam += (a >> 20) & 0xff;
  if (fam == 0x6 || fam >= 0xf) mod |= ((a >> 16) & 0xf) << 4;
  for (unsigned i = 0; i < 3; i++) {
    __get_cpuid(0x80000002 + i, &a, &b, &c, &d);
    memcpy(model + 16 * i, &a, 4); memcpy(model + 16 * i + 4, &b, 4);
    memcpy(model + 16 * i + 8, &c, 4); memcpy(model + 16 * i + 12, &d, 4);
  }
  char *m = model; while (*m == ' ') m++;
  struct utsname u; uname(&u);
  fprintf(f, "# cpu vendor=%s family=0x%x model=0x%x stepping=%u brand=%s\n# kernel %s %s\n",
          vendor, fam, mod, step, m, u.sysname, u.release);
}

/* splitmix64: the programs are determinate */
static uint64_t rs;
static uint64_t rnd(void) {
  uint64_t z = (rs += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}
static int rint_(int lo, int hi) { return lo + (int)(rnd() % (uint64_t)(hi - lo + 1)); }
static uint64_t rmant(void) { return rnd() | 0x8000000000000000ull; }

static void bx(uint8_t b[16], x80 v) { memset(b, 0, 16); memcpy(b, &v.m, 8); memcpy(b + 8, &v.se, 2); }
static void bu(uint8_t b[16], uint64_t v) { memset(b, 0, 16); memcpy(b, &v, 8); }
static uint64_t f32(int s, int e, uint32_t m) { return (uint64_t)s << 31 | (uint64_t)(e + 127) << 23 | (m & 0x7fffff); }
static uint64_t f64(int s, int e, uint64_t m) { return (uint64_t)s << 63 | (uint64_t)(e + 1023) << 52 | (m & 0xfffffffffffffull); }

static uint32_t cwof(int pc, int rc, int masks) { return 0x40 | (uint32_t)masks | (uint32_t)pc << 8 | (uint32_t)rc << 10; }

/* ---- pc: precision control on the seven instructions ---------------- */

/* One case: a and b for the stub's form.  kind: 0 add-like, 1 mul, 2 div,
 * 3 sqrt.  cat: 0 normal, 1 near overflow, 2 tiny at exponent t, 3 tiny and
 * exact. */
static void gen(const struct stub *s, int kind, int cat, int t, x80 *a, uint8_t b[16]) {
  int sa = rint_(0, 1), sb = rint_(0, 1);
  int bw = s->bw;
  /* b's exponent and value for the memory forms */
  int eb;
  uint64_t mb = rmant();
  if (kind == 3) {             /* fsqrt: only a */
    int e = cat == 0 ? rint_(-80, 80) : cat == 1 ? rint_(16370, 16383) : rint_(-16445, -16300);
    *a = mk(0, e, rmant());
    if (cat == 2 && rint_(0, 1)) *a = X(0, rnd() >> rint_(1, 63));
    memset(b, 0, 16);
    return;
  }
  if (bw == 10) eb = kind == 0 ? 0 : rint_(-8000, 8000);
  else if (bw == 4) eb = rint_(-120, 120);
  else if (bw == 8) eb = rint_(-1000, 1000);
  else eb = 0;
  if (cat == 0) eb = rint_(-60, 60);
  if (bw == 2 || (bw == 4 && s->name[strlen(s->name) - 3] == 'i')) { /* integer forms */
    int64_t v = bw == 2 ? (int16_t)rnd() : (int32_t)rnd();
    if (v == 0) v = 3;
    if (cat == 3) v = bw == 2 ? 3 : 5;
    bu(b, (uint64_t)v & (bw == 2 ? 0xffff : 0xffffffffu));
    int lv = 0; for (int64_t w = v < 0 ? -v : v; w > 1; w >>= 1) lv++;
    eb = lv;
  } else if (bw == 4) bu(b, f32(sb, eb, (uint32_t)rnd()));
  else if (bw == 8) bu(b, f64(sb, eb, rnd()));
  int ea;
  switch (cat) {
  case 0:
    ea = kind == 0 ? eb + rint_(-70, 70) : rint_(-60, 60);
    *a = mk(sa, ea, rmant());
    break;
  case 1:
    if (kind == 0) {
      /* a near the largest value; b smaller, either sign */
      *a = mk(sa, 16383, 0xffffff0000000000ull | rnd() >> 24 | rnd() % 2 << 63 | 0x8000000000000000ull);
      if (bw == 10) eb = 16383 - rint_(0, 60);
      else eb = bw == 8 ? rint_(1000, 1023) : bw == 4 ? rint_(100, 127) : eb;
      if (rint_(0, 3) == 0) a->m = 0xfffffffffffff800ull | (rnd() & 0x7ff);
    } else if (kind == 1) {
      ea = 16383 - eb + rint_(-1, 0);
      uint64_t m = rint_(0, 1) ? (0xffffff8000000000ull | rnd() >> 25) : rmant();
      *a = mk(sa, ea, m);
    } else {
      ea = 16383 + eb + rint_(-1, 0);
      *a = mk(sa, ea, rint_(0, 1) ? (0xffffff8000000000ull | rnd() >> 25) : rmant());
    }
    if (bw == 10 && kind == 0) bx(b, mk(sb, eb, mb));
    else if (bw == 10) bx(b, mk(sb, eb, rint_(0, 1) ? 0xffffffffffffffffull : mb));
    break;
  default:
    if (kind == 0) {
      /* tiny operands, the sum around 2^t */
      *a = mk(sa, t + rint_(0, 2), rmant());
      if (bw == 10) bx(b, mk(sb, t + rint_(-3, 2), rmant()));
      else *a = mk(sa, t, rmant());   /* memory forms: a tiny, b anything */
    } else if (kind == 1) {
      ea = t - eb;
      uint64_t m = cat == 3 ? 0xc000000000000000ull : rmant();
      if (bw == 10) bx(b, mk(sb, eb, cat == 3 ? 0xa000000000000000ull : mb));
      *a = mk(sa, ea, m);
    } else {
      ea = t + eb;
      if (bw == 10) bx(b, mk(sb, eb, cat == 3 ? 0x8000000000000000ull : mb));
      *a = mk(sa, ea, cat == 3 ? 0xc000000000000000ull : rmant());
    }
    break;
  }
  if (bw == 10 && cat == 0) bx(b, mk(sb, eb, mb));
}

/* A result just below the smallest normal 2^-16382: 2^-16382 * (1 - d)
 * with d between about 2^-64 and 2^-4, so that it rounds to 2^-16382 at
 * some precisions and not at others. */
static void boundary(const struct stub *s, int kind, x80 *a, uint8_t b[16]) {
  int sg = rint_(0, 1), sh = rint_(4, 63);
  uint64_t small = rnd() >> sh;           /* below 2^(64-sh) */
  if (small == 0) small = 1;
  int fwd = !(strstr(s->name, "_sti0") || (s->name[strlen(s->name) - 1] == 'p'));
  int sub = !strncmp(s->name, "fsub", 4);
  if (kind == 0) {
    /* 2^-16382 - small * 2^-16445: a = smallest normal, b = -den */
    *a = X((uint16_t)(sg << 15 | 1), 0x8000000000000000ull);
    bx(b, X((uint16_t)((sg ^ !sub) << 15), small >> 1));
    return;
  }
  if (s->bw == 8) {
    /* m64 b = 1 - 2^-53 or 1 + 2^-52 times a near 2^-16382 */
    uint64_t bv = rint_(0, 1) ? 0x3fefffffffffffffull : 0x3ff0000000000001ull;
    bu(b, bv | (uint64_t)rint_(0, 1) << 63);
    *a = X((uint16_t)(sg << 15 | 1), 0x8000000000000000ull | (rint_(0, 1) ? 0 : small));
    if (rint_(0, 1)) *a = X((uint16_t)(sg << 15), ~0ull - small);
    return;
  }
  if (kind == 1) {
    /* (1 - small 2^-64) * 2^-16382 (1 + tiny) */
    *a = X((uint16_t)(sg << 15 | 0x3ffe), ~0ull - small);
    bx(b, X((uint16_t)(rint_(0, 1) << 15 | 1), 0x8000000000000000ull | (rint_(0, 1) ? rnd() >> 60 : 0)));
    return;
  }
  /* division: 2^-16382 (1 + small 2^-71) / (1 + small 2^-63), either operand order */
  x80 num = X((uint16_t)(sg << 15 | 1), 0x8000000000000000ull | (small >> 8));
  x80 den = X((uint16_t)(rint_(0, 1) << 15 | 0x3fff), 0x8000000000000000ull | small);
  int rev = !strncmp(s->name, "fdivr", 5);
  /* forward fdiv st0i: a / b; fdiv sti0 / p: b / a; fdivr the reverse */
  if (fwd != rev) { *a = num; bx(b, den); } else { *a = den; bx(b, num); }
}

static int kindof(const char *n) {
  if (!strncmp(n, "fsqrt", 5)) return 3;
  if (!strncmp(n, "fmul", 4)) return 1;
  if (!strncmp(n, "fdiv", 4)) return 2;
  return 0;
}

static void prog_pc(int scale, int bnd) {
  FILE *f = stdout;
  cpu_line(f);
  fprintf(f, "# %s: op cw a b dest sw   (dest: the destination register, m80; sw: fnstsw at once)\n", bnd ? "pcb" : "pc");
  for (size_t i = 0; i < NSTUBS; i++) {
    const struct stub *s = &stubs[i];
    int k = kindof(s->name);
    if (s->dest <= 0) continue;
    if (strncmp(s->name, "fadd", 4) && strncmp(s->name, "fsub", 4) && strncmp(s->name, "fmul", 4) &&
        strncmp(s->name, "fdiv", 4) && strcmp(s->name, "fsqrt")) continue;
    int full = strstr(s->name, "_st0i") != NULL || k == 3;
    if (strstr(s->name, "_mi16")) continue;
    rs = 0x20d0000ull + i;
    /* the cases, then every control word on each */
    enum { MAXC = 4096 };
    static x80 as[MAXC]; static uint8_t bs[MAXC][16];
    int nc = 0;
    if (bnd) {
      /* pcb: only results just below 2^-16382, which tininess before and
       * after rounding (at 64 bits or at PC's precision) tell apart */
      rs = 0x20db000ull + i;
      if (k != 3 && (s->bw == 10 || s->bw == 8) && !strstr(s->name, "_mi"))
        for (int c = 0; c < (full ? 60 : 20) * scale; c++) { boundary(s, k, &as[nc], bs[nc]); nc++; }
      goto run;
    }
    int intform = strstr(s->name, "_mi") != NULL;
    int nn = (full ? 30 : 10) * scale, no = (full ? 30 : 10) * scale, nt = (full ? 2 : 1) * scale;
    for (int c = 0; c < nn; c++) { gen(s, k, 0, 0, &as[nc], bs[nc]); nc++; }
    if (k != 3 && !(k == 0 && s->bw != 10 && 0)) for (int c = 0; c < no; c++) { gen(s, k, 1, 0, &as[nc], bs[nc]); nc++; }
    if (k == 3) for (int c = 0; c < 20 * scale; c++) { gen(s, k, 1, 0, &as[nc], bs[nc]); nc++; }
    for (int t = -16381; t >= -16448; t--)
      for (int c = 0; c < nt; c++) {
        if (k == 3) { gen(s, k, 2, t, &as[nc], bs[nc]); nc++; continue; }
        if (k == 0 && s->bw != 10) continue;  /* tiny sums need both operands tiny */
        (void)intform;
        gen(s, k, 2, t, &as[nc], bs[nc]); nc++;
      }
    if (k == 1 || k == 2) for (int t = -16381; t >= -16448; t -= 3) { gen(s, k, 3, t, &as[nc], bs[nc]); nc++; }
  run:
    for (int pc = 0; pc <= 3; pc++) {
      if (pc == 1) continue;
      for (int rc = 0; rc < 4; rc++) {
        uint32_t cw = cwof(pc, rc, 0x3f);
        for (int c = 0; c < nc; c++) {
          struct result r;
          run(s, cw, as[c], bs[c], &r);
          fprintf(f, "%s %04x ", s->name, cw);
          px(f, as[c]); fprintf(f, " "); pb(f, bs[c], s->bw); fprintf(f, " ");
          px(f, phys(&r, s->dest)); fprintf(f, " %04x\n", r.sw);
          if (r.fault) { fprintf(stderr, "unexpected fault in pc\n"); exit(1); }
        }
      }
    }
  }
}

/* ---- other: instructions outside the seven, under PC ----------------- */

static void prog_other(void) {
  FILE *f = stdout;
  cpu_line(f);
  fprintf(f, "# other: masked, PC 00/10/11, every RC; instructions outside the seven\n");
  /* values with 64 significant bits, and some boundaries */
  x80 vals[] = {
    X(0x3fff, 0xffffffffffffffffull), X(0x3fff, 0x8000000000000001ull), X(0x4000, 0xc90fdaa22168c235ull),
    X(0xbfff, 0xaaaaaaaaaaaaaaabull), X(0x7ffe, 0xffffffffffffffffull), X(0x0001, 0x8000000000000001ull),
    X(0x0000, 0x7fffffffffffffffull), X(0x0000, 0x0000000000000001ull), X(0x403d, 0xfffffffffffffffeull),
    X(0x4002, 0xa000000000000001ull), X(0x3ffe, 0x8000008000000001ull),
  };
  int nv = sizeof vals / sizeof vals[0];
  const char *unary[] = { "fchs", "fabs", "fxam", "ftst", "frndint", "fstp80", "fst32", "fst64",
                          "fist32", "fistp64", "fisttp64" };
  const char *cmp[] = { "fcom_st1", "fucom_st1", "fcomi", "fucomi" };
  uint8_t zero[16] = {0};
  for (int pc = 0; pc <= 3; pc++) {
    if (pc == 1) continue;
    for (int rc = 0; rc < 4; rc++) {
      uint32_t cw = cwof(pc, rc, 0x3f);
      struct result r;
      for (size_t u = 0; u < sizeof unary / sizeof *unary; u++)
        for (int v = 0; v < nv; v++) { run(find(unary[u]), cw, vals[v], zero, &r); report(f, find(unary[u]), cw, vals[v], zero, &r); }
      for (size_t u = 0; u < sizeof cmp / sizeof *cmp; u++)
        for (int v = 0; v < nv; v++) {
          uint8_t b[16]; x80 w = vals[v]; w.m ^= 1; bx(b, w);
          run(find(cmp[u]), cw, vals[v], b, &r); report(f, find(cmp[u]), cw, vals[v], b, &r);
        }
      /* fcom m64 against the m64 of a 53-bit value, a = the same + 2^-63 */
      { uint8_t b[16]; bu(b, 0x3fffffffffffffffull);
        x80 a = X(0x3fff, 0xfffffffffffff800ull | 1);
        run(find("fcom_m64"), cw, a, b, &r); report(f, find("fcom_m64"), cw, a, b, &r); }
      uint64_t l64[] = { 0x3fffffffffffffffull, 0x000fffffffffffffull, 0x0000000000000001ull, 0x7fefffffffffffffull, 0x3ff0000010000001ull };
      for (size_t v = 0; v < sizeof l64 / sizeof *l64; v++) { uint8_t b[16]; bu(b, l64[v]); run(find("fld64"), cw, X(0, 0), b, &r); report(f, find("fld64"), cw, X(0, 0), b, &r); }
      uint64_t l32[] = { 0x3fffffff, 0x007fffff, 0x00000001, 0x7f7fffff };
      for (size_t v = 0; v < sizeof l32 / sizeof *l32; v++) { uint8_t b[16]; bu(b, l32[v]); run(find("fld32"), cw, X(0, 0), b, &r); report(f, find("fld32"), cw, X(0, 0), b, &r); }
      { uint8_t b[16]; bx(b, vals[0]); run(find("fld80"), cw, X(0, 0), b, &r); report(f, find("fld80"), cw, X(0, 0), b, &r); }
      uint64_t i64[] = { 0x7fffffffffffffffull, 0x123456789abcdef1ull, 0x8000000000000001ull, 0x0000000001000001ull, 0x0020000000000001ull };
      for (size_t v = 0; v < sizeof i64 / sizeof *i64; v++) { uint8_t b[16]; bu(b, i64[v]); run(find("fild64"), cw, X(0, 0), b, &r); report(f, find("fild64"), cw, X(0, 0), b, &r); }
      uint64_t i32[] = { 0x7fffffff, 0x01000001 };
      for (size_t v = 0; v < 2; v++) { uint8_t b[16]; bu(b, i32[v]); run(find("fild32"), cw, X(0, 0), b, &r); report(f, find("fild32"), cw, X(0, 0), b, &r); }
      /* the integer memory forms of the seven with a 32-bit integer, for
       * comparison: fiadd m32int of 0x01000001 to +0 */
      { uint8_t b[16]; bu(b, 0x01000001); run(find("fadd_mi32"), cw, X(0, 0), b, &r); report(f, find("fadd_mi32"), cw, X(0, 0), b, &r); }
    }
  }
}

/* ---- unmasked: exception outcomes ------------------------------------ */

#define ONE { 0x8000000000000000ull, 0x3fff }
#define TWO { 0x8000000000000000ull, 0x4000 }
#define THREE { 0xc000000000000000ull, 0x4000 }
#define HALF { 0x8000000000000000ull, 0x3ffe }
#define ZERO { 0, 0x0000 }
#define NZERO { 0, 0x8000 }
#define INF { 0x8000000000000000ull, 0x7fff }
#define NINF { 0x8000000000000000ull, 0xffff }
#define QNAN { 0xc000000000000123ull, 0x7fff }
#define SNAN { 0x8000000000000456ull, 0x7fff }
#define DEN { 0x4000000000000001ull, 0x0000 }
#define PDEN { 0x8000000000000001ull, 0x0000 }
#define UNN { 0x4000000000000000ull, 0x3fff }
#define BIG { 0xc000000000000001ull, 0x7ffe }
#define NBIG { 0xc000000000000001ull, 0xfffe }
#define TINY { 0xc000000000000001ull, 0x0001 }
#define TINY2 { 0x8000000000000003ull, 0x0001 }
#define NTINY { 0x8000000000000000ull, 0x8001 }
#define TQ { 0xc000000000000000ull, 0x3ffe }
#define EPS { 0x8000000000000000ull, 0x3fbf }
#define EPS3 { 0xc000000000000000ull, 0x3fbf }
#define PCV { 0x8000000100000001ull, 0x3fff }
#define M1 { 0x8000000000000000ull, 0xbfff }

struct pair { const char *what; x80 a, b; };
static const struct pair rpairs[] = {
  { "snan+one", SNAN, ONE }, { "one+snan", ONE, SNAN }, { "qnan+den", QNAN, DEN }, { "den+qnan", DEN, QNAN },
  { "snan+den", SNAN, DEN }, { "unn+one", UNN, ONE }, { "unn+snan", UNN, SNAN }, { "inf,inf", INF, INF },
  { "inf,-inf", INF, NINF }, { "zero,inf", ZERO, INF }, { "zero,zero", ZERO, ZERO }, { "one,zero", ONE, ZERO },
  { "den,zero", DEN, ZERO }, { "zero,den", ZERO, DEN }, { "den,one", DEN, ONE }, { "one,den", ONE, DEN }, { "den,two", DEN, TWO },
  { "pden,zero", PDEN, ZERO }, { "big,big", BIG, BIG }, { "big,-big", BIG, NBIG }, { "big,half", BIG, HALF },
  { "tiny,tiny", TINY, TINY }, { "tiny,tq", TINY, TQ }, { "tiny,two", TINY, TWO }, { "tiny,-tiny2", TINY, NTINY },
  { "tiny2,-tiny", TINY2, NTINY }, { "den,den", DEN, DEN },
  { "one,eps", ONE, EPS }, { "one,eps3", ONE, EPS3 }, { "one,three", ONE, THREE }, { "pcv,one", PCV, ONE },
  { "pcv,two", PCV, TWO }, { "big,two", BIG, TWO }, { "tiny,half", TINY, HALF },
};
struct mpair { const char *what; x80 a; uint64_t b; };
static const struct mpair m32pairs[] = {
  { "one,snan32", ONE, 0x7fa00000 }, { "one,qnan32", ONE, 0x7fc00001 }, { "one,den32", ONE, 0x00000001 },
  { "den,den32", DEN, 0x00000001 }, { "qnan,den32", QNAN, 0x00000001 }, { "one,zero32", ONE, 0 }, { "den,zero32", DEN, 0 },
  { "big,max32", BIG, 0x7f7fffff }, { "tiny,min32", TINY, 0x00800000 }, { "one,eps32", ONE, 0x2f800000 },
  { "pcv,one32", PCV, 0x3f800000 }, { "inf,inf32", INF, 0x7f800000 }, { "zero,inf32", ZERO, 0x7f800000 },
};
static const struct mpair m64pairs[] = {
  { "one,snan64", ONE, 0x7ff4000000000000ull }, { "one,den64", ONE, 1 }, { "den,den64", DEN, 1 },
  { "qnan,den64", QNAN, 1 }, { "one,zero64", ONE, 0 }, { "big,max64", BIG, 0x7fefffffffffffffull },
  { "tiny,min64", TINY, 0x0010000000000000ull }, { "one,eps64", ONE, 0x3bf0000000000000ull },
  { "inf,inf64", INF, 0x7ff0000000000000ull },
};
static const struct mpair mi32pairs[] = {
  { "one,i0", ONE, 0 }, { "big,imax", BIG, 0x7fffffff }, { "tiny,i3", TINY, 3 }, { "snan,i1", SNAN, 1 }, { "den,i1", DEN, 1 },
  { "one,i3", ONE, 3 },
};
static const struct pair upairs[] = {   /* unary / stores; b unused */
  { "snan", SNAN, ZERO }, { "qnan", QNAN, ZERO }, { "-one", M1, ZERO }, { "den", DEN, ZERO }, { "pden", PDEN, ZERO },
  { "unn", UNN, ZERO }, { "two", TWO, ZERO }, { "tiny", TINY, ZERO }, { "big", BIG, ZERO }, { "-zero", NZERO, ZERO },
  { "inf", INF, ZERO }, { "pcv", PCV, ZERO },
  { "2^200", { 0x8000000000000000ull, 0x40c7 }, ZERO }, { "1.5*2^200", { 0xc000000000000001ull, 0x40c7 }, ZERO },
  { "2^-140", { 0x8000000000000000ull, 0x3f73 }, ZERO }, { "1.5*2^-140", { 0xc000000000000001ull, 0x3f73 }, ZERO },
  { "2^-200", { 0x8000000000000000ull, 0x3f37 }, ZERO }, { "2^-1060", { 0x8000000000000000ull, 0x3bdb }, ZERO },
  { "1.5*2^-1060", { 0xc000000000000001ull, 0x3bdb }, ZERO }, { "2^2000", { 0x8000000000000000ull, 0x47cf }, ZERO },
  { "max32+", { 0xffffff8000000000ull, 0x407e }, ZERO }, { "min32-", { 0xffffff8000000000ull, 0x3f80 }, ZERO },
  { "1.5", { 0xc000000000000000ull, 0x3fff }, ZERO }, { "2.5", { 0xa000000000000000ull, 0x4000 }, ZERO },
  { "-2.5", { 0xa000000000000000ull, 0xc000 }, ZERO }, { "1+2^-40", { 0x8000000001000000ull, 0x3fff }, ZERO },
  { "2^31", { 0x8000000000000000ull, 0x401e }, ZERO }, { "-2^31", { 0x8000000000000000ull, 0xc01e }, ZERO },
  { "-2^31-.5", { 0x8000000080000000ull, 0xc01e }, ZERO }, { "2^40", { 0x8000000000000000ull, 0x4027 }, ZERO },
  { "40000", { 0x9c40000000000000ull, 0x400e }, ZERO }, { "2^63", { 0x8000000000000000ull, 0x403e }, ZERO },
  { "-2^63", { 0x8000000000000000ull, 0xc03e }, ZERO },
};
struct lval { const char *what; const char *op; uint64_t b; };
static const struct lval loads[] = {
  { "snan32", "fld32", 0x7fa00001 }, { "qnan32", "fld32", 0x7fc00001 }, { "den32", "fld32", 0x00000001 },
  { "den32b", "fld32", 0x807fffff }, { "one32", "fld32", 0x3f800000 }, { "inf32", "fld32", 0x7f800000 },
  { "snan64", "fld64", 0x7ff4000000000001ull }, { "den64", "fld64", 0x0000000000000001ull },
  { "den64b", "fld64", 0x800fffffffffffffull }, { "one64", "fld64", 0x3ff0000000000000ull },
  { "i16", "fild16", 0x8000 }, { "i32", "fild32", 0x7fffffff }, { "i64", "fild64", 0x7fffffffffffffffull },
};

static const int maskset[] = { 0x3f, 0x3e, 0x3d, 0x3b, 0x37, 0x2f, 0x1f, 0x00 };

static void cwlist(uint32_t *cws, int *n) {
  int k = 0;
  for (int m = 0; m < 8; m++) cws[k++] = cwof(3, 0, maskset[m]);
  for (int pc = 0; pc <= 2; pc += 2) { cws[k++] = cwof(pc, 0, 0x3f); cws[k++] = cwof(pc, 0, 0x00); cws[k++] = cwof(pc, 0, 0x27); }
  for (int rc = 1; rc < 4; rc++) { cws[k++] = cwof(3, rc, 0x3f); cws[k++] = cwof(3, rc, 0x00); }
  *n = k;
}

static void one(FILE *f, const char *what, const struct stub *s, uint32_t cw, x80 a, const uint8_t b[16]) {
  struct result r;
  run(s, cw, a, b, &r);
  fprintf(f, "[%s] ", what);
  report(f, s, cw, a, b, &r);
}

static void prog_unmasked(void) {
  FILE *f = stdout;
  cpu_line(f);
  fprintf(f, "# unmasked: [case] then the report line; control words: PC 11 RC 00 with all masked, each one\n"
             "# unmasked, all unmasked; PC 00 and 10 masked/all unmasked/OE+UE+PE... (mask 0x27); RC 01..11 masked/all unmasked\n");
  uint32_t cws[32]; int ncw; cwlist(cws, &ncw);
  const char *ops[] = { "fadd", "fsub", "fsubr", "fmul", "fdiv", "fdivr" };
  for (int w = 0; w < ncw; w++) {
    uint32_t cw = cws[w];
    for (int o = 0; o < 6; o++) {
      char nm[32];
      const char *forms[] = { "_st0i", "_sti0", "p" };
      for (int fm = 0; fm < 3; fm++) {
        snprintf(nm, sizeof nm, "%s%s", ops[o], forms[fm]);
        for (size_t p = 0; p < sizeof rpairs / sizeof *rpairs; p++) {
          if (fm > 0 && strncmp(rpairs[p].what, "snan", 4) && strncmp(rpairs[p].what, "big,big", 7) &&
              strncmp(rpairs[p].what, "tiny,tiny", 9) && strncmp(rpairs[p].what, "one,eps", 7) &&
              strncmp(rpairs[p].what, "den,one", 7) && strncmp(rpairs[p].what, "one,zero", 8) &&
              strncmp(rpairs[p].what, "zero,zero", 9)) continue;
          uint8_t b[16]; bx(b, rpairs[p].b);
          one(f, rpairs[p].what, find(nm), cw, rpairs[p].a, b);
        }
      }
      snprintf(nm, sizeof nm, "%s_m32", ops[o]);
      for (size_t p = 0; p < sizeof m32pairs / sizeof *m32pairs; p++) { uint8_t b[16]; bu(b, m32pairs[p].b); one(f, m32pairs[p].what, find(nm), cw, m32pairs[p].a, b); }
      snprintf(nm, sizeof nm, "%s_m64", ops[o]);
      for (size_t p = 0; p < sizeof m64pairs / sizeof *m64pairs; p++) { uint8_t b[16]; bu(b, m64pairs[p].b); one(f, m64pairs[p].what, find(nm), cw, m64pairs[p].a, b); }
      snprintf(nm, sizeof nm, "%s_mi32", ops[o]);
      for (size_t p = 0; p < sizeof mi32pairs / sizeof *mi32pairs; p++) { uint8_t b[16]; bu(b, mi32pairs[p].b); one(f, mi32pairs[p].what, find(nm), cw, mi32pairs[p].a, b); }
    }
    const char *un[] = { "fsqrt", "fchs", "fabs", "fxam", "ftst", "frndint", "fst32", "fstp32", "fst64", "fstp64",
                         "fstp80", "fist16", "fist32", "fistp16", "fistp32", "fistp64", "fisttp16", "fisttp32", "fisttp64" };
    for (size_t u = 0; u < sizeof un / sizeof *un; u++)
      for (size_t p = 0; p < sizeof upairs / sizeof *upairs; p++) {
        uint8_t b[16] = {0};
        one(f, upairs[p].what, find(un[u]), cw, upairs[p].a, b);
      }
    const char *cmps[] = { "fcom_st1", "fcomp_st1", "fcompp", "fucom_st1", "fucompp", "fcomi", "fcomip", "fucomi", "fucomip" };
    const struct pair cp[] = { { "one,qnan", ONE, QNAN }, { "qnan,one", QNAN, ONE }, { "one,snan", ONE, SNAN },
                               { "snan,qnan", SNAN, QNAN }, { "den,one", DEN, ONE }, { "den,qnan", DEN, QNAN },
                               { "unn,one", UNN, ONE }, { "one,two", ONE, TWO }, { "two,one", TWO, ONE }, { "one,one", ONE, ONE } };
    for (size_t c = 0; c < sizeof cmps / sizeof *cmps; c++)
      for (size_t p = 0; p < sizeof cp / sizeof *cp; p++) { uint8_t b[16]; bx(b, cp[p].b); one(f, cp[p].what, find(cmps[c]), cw, cp[p].a, b); }
    const struct mpair cm32[] = { { "one,qnan32", ONE, 0x7fc00000 }, { "one,snan32", ONE, 0x7fa00000 }, { "one,den32", ONE, 1 }, { "two,one32", TWO, 0x3f800000 } };
    for (size_t p = 0; p < 4; p++) { uint8_t b[16]; bu(b, cm32[p].b); one(f, cm32[p].what, find("fcom_m32"), cw, cm32[p].a, b); }
    const struct mpair cm64[] = { { "one,qnan64", ONE, 0x7ff8000000000000ull }, { "one,snan64", ONE, 0x7ff4000000000000ull }, { "one,den64", ONE, 1 } };
    for (size_t p = 0; p < 3; p++) { uint8_t b[16]; bu(b, cm64[p].b); one(f, cm64[p].what, find("fcom_m64"), cw, cm64[p].a, b); }
    for (size_t l = 0; l < sizeof loads / sizeof *loads; l++) { uint8_t b[16]; bu(b, loads[l].b); x80 z = ZERO; one(f, loads[l].what, find(loads[l].op), cw, z, b); }
    { uint8_t b[16]; x80 sn = SNAN, dn = DEN, z = ZERO; bx(b, sn); one(f, "snan80", find("fld80"), cw, z, b); bx(b, dn); one(f, "den80", find("fld80"), cw, z, b); }
  }
}

/* ---- c1: C1 under PC and under unmasked OE/UE ------------------------ */

static void prog_c1(void) {
  FILE *f = stdout;
  cpu_line(f);
  fprintf(f, "# c1: [case] report lines.  Register destinations: fmul/fdiv/fadd overflow and underflow with\n"
             "# random significands, OE/UE masked and unmasked, PC 00/10/11, every RC.  Memory destinations:\n"
             "# fst/fstp m32/m64 overflow, underflow, inexact; fist/fistp inexact; OE/UE/PE masked and unmasked.\n");
  rs = 0xc1c1c1ull;
  static const int mk_[] = { 0x3f, 0x37, 0x2f, 0x1f, 0x07 };  /* masked; OE; UE; PE; OE+UE+PE unmasked */
  enum { NR = 48 };
  struct { const char *what; const char *op; x80 a, b; } rc_[NR];
  for (int i = 0; i < NR; i++) {
    int typ = i % 6, s1 = rint_(0, 1), s2 = rint_(0, 1);
    uint64_t m1 = rmant(), m2 = rmant();
    if (i % 12 >= 6) { m1 = 0xffffff7fffffffffull | rnd() % 2 << 39; m2 = 0x8000000000000000ull; } /* near rounding boundaries */
    switch (typ) {
    case 0: rc_[i].what = "mul-ovf"; rc_[i].op = "fmul_st0i"; rc_[i].a = mk(s1, 9000, m1); rc_[i].b = mk(s2, 7383 + rint_(0, 200), m2); break;
    case 1: rc_[i].what = "mul-unf"; rc_[i].op = "fmul_st0i"; rc_[i].a = mk(s1, -9000, m1); rc_[i].b = mk(s2, -7382 - rint_(0, 200), m2); break;
    case 2: rc_[i].what = "div-ovf"; rc_[i].op = "fdiv_st0i"; rc_[i].a = mk(s1, 9000, m1); rc_[i].b = mk(s2, -7383 - rint_(0, 200), m2 | 1); break;
    case 3: rc_[i].what = "div-unf"; rc_[i].op = "fdiv_st0i"; rc_[i].a = mk(s1, -9000, m1); rc_[i].b = mk(s2, 7382 + rint_(0, 200), m2 | 1); break;
    case 4: rc_[i].what = "add-ovf"; rc_[i].op = "fadd_st0i"; rc_[i].a = mk(s1, 16383, m1); rc_[i].b = mk(s1, 16383 - rint_(0, 30), m2); break;
    default: rc_[i].what = "mul-unf-sub"; rc_[i].op = "fmul_sti0"; rc_[i].a = mk(s1, -8200, m1); rc_[i].b = mk(s2, -8200 + rint_(0, 40), m2); break;
    }
  }
  for (int pc = 0; pc <= 3; pc++) {
    if (pc == 1) continue;
    for (int rc = 0; rc < 4; rc++)
      for (int m = 0; m < 5; m++) {
        uint32_t cw = cwof(pc, rc, mk_[m]);
        for (int i = 0; i < NR; i++) { uint8_t b[16]; bx(b, rc_[i].b); one(f, rc_[i].what, find(rc_[i].op), cw, rc_[i].a, b); }
      }
  }
  /* stores */
  x80 sv[24]; const char *sw_[24]; int ns = 0;
  rs = 0xc1c1c2ull;
  for (int i = 0; i < 4; i++) { sv[ns] = mk(rint_(0, 1), 128 + i, rmant()); sw_[ns++] = "ovf32"; }
  for (int i = 0; i < 4; i++) { sv[ns] = mk(rint_(0, 1), -130 - 5 * i, rmant()); sw_[ns++] = "unf32"; }
  for (int i = 0; i < 2; i++) { sv[ns] = mk(rint_(0, 1), 127, 0xffffff8000000000ull | rnd() >> 26); sw_[ns++] = "max32-round"; }
  for (int i = 0; i < 2; i++) { sv[ns] = mk(rint_(0, 1), -127, 0xffffff8000000000ull | rnd() >> 26); sw_[ns++] = "min32-round"; }
  for (int i = 0; i < 4; i++) { sv[ns] = mk(rint_(0, 1), 1024 + i, rmant()); sw_[ns++] = "ovf64"; }
  for (int i = 0; i < 4; i++) { sv[ns] = mk(rint_(0, 1), -1030 - 9 * i, rmant()); sw_[ns++] = "unf64"; }
  for (int i = 0; i < 4; i++) { sv[ns] = mk(rint_(0, 1), rint_(0, 20), rmant()); sw_[ns++] = "inexact"; }
  const char *sops[] = { "fst32", "fstp32", "fst64", "fstp64", "fist32", "fistp64", "fisttp64" };
  for (int pc = 0; pc <= 3; pc++) {
    if (pc == 1) continue;
    for (int rc = 0; rc < 4; rc++)
      for (int m = 0; m < 5; m++) {
        uint32_t cw = cwof(pc, rc, mk_[m]);
        for (size_t o = 0; o < sizeof sops / sizeof *sops; o++)
          for (int i = 0; i < ns; i++) { uint8_t b[16] = {0}; one(f, sw_[i], find(sops[o]), cw, sv[i], b); }
      }
  }
}

static int parse_hex(const char *s, uint8_t out[16]) {
  memset(out, 0, 16);
  char buf[64]; size_t j = 0;
  for (; *s && j < 63; s++) if (*s != ':') buf[j++] = *s;
  buf[j] = 0;
  size_t n = strlen(buf);
  if (n == 0 || n > 32) return 0;
  for (size_t k = 0; k < n; k++) {
    char ch = buf[n - 1 - k];
    int v = ch >= '0' && ch <= '9' ? ch - '0' : ch >= 'a' && ch <= 'f' ? ch - 'a' + 10 : ch >= 'A' && ch <= 'F' ? ch - 'A' + 10 : -1;
    if (v < 0) return 0;
    out[k / 2] |= (uint8_t)(v << (4 * (k % 2)));
  }
  return 1;
}


/* ---- cwseq: fldcw after a masked flag (Env.fldcw) ----------------------- */

extern void obs_cwseq_fdiv(const void *, void *, const uint16_t *, uint16_t *);
extern void obs_cwseq_fmul(const void *, void *, const uint16_t *, uint16_t *);

struct cwres { uint16_t sw[3]; int fault, at; uint16_t fcw, fsw; };

static void run_cwseq(void (*fn)(const void *, void *, const uint16_t *, uint16_t *),
                      x80 a, x80 b, const uint16_t cws[3], struct cwres *r) {
  static uint8_t in[64] __attribute__((aligned(64)));
  static uint8_t out[1024] __attribute__((aligned(64)));
  static volatile uint16_t sws[4];
  static uint16_t cwv[4];
  memset(in, 0, sizeof in);
  memcpy(in, &a.m, 8); memcpy(in + 8, &a.se, 2);
  memcpy(in + 16, &b.m, 8); memcpy(in + 24, &b.se, 2);
  memset(out, 0xee, sizeof out);
  memcpy(cwv, cws, 6);
  for (int i = 0; i < 4; i++) sws[i] = 0xeeee;
  memset(r, 0, sizeof *r);
  r->at = -1;
  const uint8_t *img;
  if (sigsetjmp(jb, 1) == 0) {
    in_stub = 1;
    fn(in, out, cwv, (uint16_t *)sws);
    in_stub = 0;
    img = out + 32;
  } else {
    static const uint16_t dflt = 0x037f;
    __asm__ volatile("fninit; fldcw %0" : : "m"(dflt));
    r->fault = 1; r->at = ctx_at;
    img = ctx_img;
  }
  for (int i = 0; i < 3; i++) r->sw[i] = sws[i];
  memcpy(&r->fcw, img, 2); memcpy(&r->fsw, img + 2, 2);
}

static void prog_cwseq(void) {
  FILE *f = stdout;
  cpu_line(f);
  fprintf(f, "# cwseq: an operation under cw0 (all masked), then fldcw cw1, then fldcw cw2;\n"
             "# sw0/sw1/sw2: fnstsw after each step (eeee: the step did not run); fault: SIGFPE,\n"
             "# at: the opcode byte at the fault (d9 an fldcw, 9b the final fwait); fcw/fsw:\n"
             "# the control and status words of the fault context, or of the image before fwait\n");
  struct { const char *name; void (*fn)(const void *, void *, const uint16_t *, uint16_t *);
           x80 a, b; unsigned raised; } ops[] = {
    { "IE", obs_cwseq_fdiv, X(0, 0), X(0, 0), 0x01 },                              /* 0/0 */
    { "DE", obs_cwseq_fmul, X(0, 0x4000000000000000ull), X(0x3fff, 0x8000000000000000ull), 0x02 },
    { "ZE", obs_cwseq_fdiv, X(0x3fff, 0x8000000000000000ull), X(0, 0), 0x04 },     /* 1/0 */
    { "OE", obs_cwseq_fmul, X(0x7ffe, 0x8000000000000000ull), X(0x7ffe, 0x8000000000000000ull), 0x28 },
    { "UE", obs_cwseq_fmul, X(0x0001, 0x8000000000000000ull), X(0x0001, 0x8000000000000000ull), 0x30 },
    { "PE", obs_cwseq_fdiv, X(0x3fff, 0x8000000000000000ull), X(0x4000, 0xc000000000000000ull), 0x20 },
    { "none", obs_cwseq_fmul, X(0x3fff, 0x8000000000000000ull), X(0x3fff, 0x8000000000000000ull), 0x00 },
  };
  for (size_t k = 0; k < sizeof ops / sizeof ops[0]; k++) {
    /* the sequences: (cw1, cw2, label) */
    uint16_t seq[64][2]; const char *lab[64]; int n = 0;
    for (int fl = 0; fl < 6; fl++) {
      uint16_t u = (uint16_t)(0x037f & ~(1u << fl));
      int set = (ops[k].raised >> fl) & 1;
      seq[n][0] = u; seq[n][1] = 0x037f; lab[n++] = set ? "unmask-set,remask" : "unmask-clear,remask";
      seq[n][0] = 0x037f; seq[n][1] = u; lab[n++] = set ? "masked,unmask-set" : "masked,unmask-clear";
      seq[n][0] = u; seq[n][1] = u; lab[n++] = set ? "unmask-set,again" : "unmask-clear,again";
    }
    seq[n][0] = 0x0340; seq[n][1] = 0x037f; lab[n++] = "unmask-all,remask";
    seq[n][0] = 0x037f; seq[n][1] = 0x037f; lab[n++] = "masked,masked";
    seq[n][0] = 0x037b; seq[n][1] = 0x037f; lab[n++] = "cw037b,remask";
    for (int i = 0; i < n; i++) {
      uint16_t cws[3] = { 0x037f, seq[i][0], seq[i][1] };
      struct cwres r;
      run_cwseq(ops[k].fn, ops[k].a, ops[k].b, cws, &r);
      fprintf(f, "[%s] cwseq %s cw0=%04x cw1=%04x cw2=%04x a=", ops[k].name, lab[i], cws[0], cws[1], cws[2]);
      px(f, ops[k].a); fprintf(f, " b="); px(f, ops[k].b);
      fprintf(f, " sw0=%04x sw1=%04x sw2=%04x fault=%d at=", r.sw[0], r.sw[1], r.sw[2], r.fault);
      if (r.fault) fprintf(f, "%02x", r.at); else fprintf(f, "-");
      fprintf(f, " fcw=%04x fsw=%04x\n", r.fcw, r.fsw);
    }
  }
}

int main(int argc, char **argv) {
  install();
  if (argc < 2) { fprintf(stderr, "usage: x87-obs cpu|run|pc|pcb|other|unmasked|c1|cwseq\n"); return 2; }
  if (!strcmp(argv[1], "cpu")) { cpu_line(stdout); return 0; }
  if (!strcmp(argv[1], "pc")) { prog_pc(argc > 2 ? atoi(argv[2]) : 1, 0); return 0; }
  if (!strcmp(argv[1], "pcb")) { prog_pc(argc > 2 ? atoi(argv[2]) : 1, 1); return 0; }
  if (!strcmp(argv[1], "other")) { prog_other(); return 0; }
  if (!strcmp(argv[1], "unmasked")) { prog_unmasked(); return 0; }
  if (!strcmp(argv[1], "c1")) { prog_c1(); return 0; }
  if (!strcmp(argv[1], "cwseq")) { prog_cwseq(); return 0; }
  if (!strcmp(argv[1], "run") && argc >= 5) {
    const struct stub *s = find(argv[2]);
    uint8_t cwv[16], av[16], bv[16] = {0};
    if (!s || !parse_hex(argv[3], cwv) || !parse_hex(argv[4], av) || (argc > 5 && !parse_hex(argv[5], bv))) {
      fprintf(stderr, "bad arguments\n"); return 2;
    }
    uint32_t cw = (uint32_t)cwv[0] | (uint32_t)cwv[1] << 8;
    x80 a; memcpy(&a.m, av, 8); memcpy(&a.se, av + 8, 2);
    struct result r;
    run(s, cw, a, bv, &r);
    report(stdout, s, cw, a, bv, &r);
    return 0;
  }
  fprintf(stderr, "usage: x87-obs cpu|run <op> <cw> <a> [<b>]|pc [scale]|pcb [scale]|other|unmasked|c1|cwseq\n");
  return 2;
}
