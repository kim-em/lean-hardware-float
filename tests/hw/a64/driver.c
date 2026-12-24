/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE. */

/* AArch64 hardware differential-testing driver for lean-hardware-float: the A64
 * counterpart of tests/hw/driver.c, speaking the same line protocol with
 * the FPCR/FPSR in place of MXCSR.  The protocol is described in full in
 * tests/hw/a64/README.md; in brief (all numbers hexadecimal, no 0x):
 *
 *   <op> <fpcr> <a> <b> <c> [<fpsr_in> [<pre>]]
 *       Run the stub a64_<op> (ops.S) on operands a, b, c with FPCR := fpcr,
 *       FPSR := fpsr_in (default 0) and the destination preloaded with pre
 *       (default A5A5A5A5A5A5A5A5; for fcmp/fcmpe NZCV := pre & F).
 *       "R <result> <fpsr>"                  completed
 *       "F <reg> <dest> <fpsr> <cause>"      trapped (SIGFPE); reg is
 *                                            v0, x0 or nzcv
 *       "U <reason> <op>"                    not supported here: reason is
 *                                            no-fp16, no-bf16, no-frintts or traps
 *       "E <reason> <op> ..."                rejected / infrastructure error
 *   cpu        "C midr=... implementer=... part=... ... traps=<mask>"
 *   ops        "O <op> <op> ..."   every op runnable on this CPU
 *   traps      "T <mask>"          FPCR trap-enable bits that stick
 *   sweep <op> <fpcr> <start> <count> <pre> [<fpsr_in>]
 *              "S <count>" then count binary 16-byte records (little-endian,
 *              as tests/hw/driver.c), or a single U/E line
 *   sweep2 <op> <fpcr> <start> <count> <pre> [<fpsr_in>]
 *              as sweep, over operand pairs: index i runs a = i & FFFF,
 *              b = (i >> 16) & FFFF (every pair of half operands for
 *              i < 2^32)
 *   selfcheck  run the built-in known-answer cases ("K ..." lines)
 *
 * Every reply line is flushed at once, so a client may keep the driver on a
 * pipe and wait for each reply.  Tokens must be complete hexadecimal
 * numbers of at most 16 digits; anything else is "E bad-args".
 *
 * Run with --selfcheck to run only the known-answer cases and exit with
 * status 1 if any fails.  FEAT_FP is a prerequisite: without it the driver
 * exits with status 2 at startup, before touching FPCR.  The process pins
 * itself to the CPU it starts on, and reports that CPU's MIDR_EL1.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <ucontext.h>
#include <unistd.h>

/* Linux delivers FPE_FLTUNK (14, include/uapi/asm-generic/siginfo.h) for a trapped
 * floating-point exception whose cause the kernel cannot tell; on A64FX under kernel
 * 4.18.0-348.el8_5 every trap arrives this way. Older C libraries (glibc 2.28, as in
 * RHEL/Rocky 8) do not define the name, and without it is_fp_trap_code rejects a genuine trap. */
#ifndef FPE_FLTUNK
#define FPE_FLTUNK 14
#endif

#if !defined(__aarch64__)
#error "tests/hw/a64 is the AArch64 driver; build tests/hw for x86-64"
#endif
#if defined(__AARCH64EB__) || (defined(__BYTE_ORDER__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__)
#error "tests/hw/a64 supports little-endian AArch64 only (ops.S and the sweep records assume it)"
#endif

/* Linux arm64 hwcap bits (arch/arm64/include/uapi/asm/hwcap.h), in case
 * the C library headers predate them. */
#ifndef HWCAP_FP
#define HWCAP_FP (1UL << 0)
#endif
#ifndef HWCAP_FPHP
#define HWCAP_FPHP (1UL << 9)
#endif
#ifndef HWCAP_ASIMDHP
#define HWCAP_ASIMDHP (1UL << 10)
#endif
#ifndef HWCAP2_BF16
#define HWCAP2_BF16 (1UL << 14)
#endif
#ifndef HWCAP2_FRINT
#define HWCAP2_FRINT (1UL << 8)
#endif
#ifndef HWCAP2_AFP
#define HWCAP2_AFP (1UL << 20)
#endif

/* FPCR fields (DDI 0487, FPCR). */
#define FPCR_FIZ   (1u << 0)
#define FPCR_AH    (1u << 1)
#define FPCR_NEP   (1u << 2)
#define FPCR_IOE   (1u << 8)
#define FPCR_DZE   (1u << 9)
#define FPCR_OFE   (1u << 10)
#define FPCR_UFE   (1u << 11)
#define FPCR_IXE   (1u << 12)
#define FPCR_IDE   (1u << 15)
#define FPCR_FZ16  (1u << 19)
#define FPCR_RMODE (3u << 22)
#define FPCR_FZ    (1u << 24)
#define FPCR_DN    (1u << 25)
#define FPCR_AHP   (1u << 26)
#define FPCR_TRAPS (FPCR_IOE | FPCR_DZE | FPCR_OFE | FPCR_UFE | FPCR_IXE | FPCR_IDE)
#define FPCR_AFP   (FPCR_FIZ | FPCR_AH | FPCR_NEP)
#define FPCR_CTRL  (FPCR_FZ16 | FPCR_RMODE | FPCR_FZ | FPCR_DN | FPCR_AHP)
#define FPCR_OK    (FPCR_CTRL | FPCR_TRAPS)

/* FPSR: the six cumulative exception flags, and QC. */
#define FPSR_IOC 0x01u
#define FPSR_DZC 0x02u
#define FPSR_OFC 0x04u
#define FPSR_UFC 0x08u
#define FPSR_IXC 0x10u
#define FPSR_IDC 0x80u
#define FPSR_QC  (1u << 27)
#define FPSR_OK  (FPSR_IOC | FPSR_DZC | FPSR_OFC | FPSR_UFC | FPSR_IXC | FPSR_IDC | FPSR_QC)

#define DEFAULT_PRE 0xA5A5A5A5A5A5A5A5ull

struct a64_io {
  uint64_t a, b, c, pre, fpcr, fpsr_in;
  uint64_t result, fpsr_out, fpcr_rb;
};
_Static_assert(sizeof(struct a64_io) == 72, "a64_io layout is shared with ops.S");

typedef void (*stub_t)(struct a64_io *);
enum kind { K_V, K_X, K_N };          /* destination: v0, x0, NZCV */
enum feat { F_FP, F_FP16, F_BF16, F_FRINTTS };
static const char *const kind_name[] = { "v0", "x0", "nzcv" };
static const char *const feat_name[] = { "fp", "no-fp16", "no-bf16", "no-frintts" };

/* The op list.  Arithmetic and compares at H (FEAT_FP16), S and D; fcvt
 * between all three (FEAT_FP only); scvtf/ucvtf from W/X (to H: FEAT_FP16);
 * the ten float-to-integer conversions from H (FEAT_FP16), S, D to W/X;
 * bfcvt (FEAT_BF16); frint{n,a,p,m,z,i,x} at H (FEAT_FP16), S and D;
 * frint32z/32x/64z/64x at S and D (FEAT_FRINTTS). */
#define HSD(X, mn, k) X(mn##_h, k, F_FP16) X(mn##_s, k, F_FP) X(mn##_d, k, F_FP)
#define I2F(X, mn)                                                            \
  X(mn##_w2h, K_V, F_FP16) X(mn##_w2s, K_V, F_FP) X(mn##_w2d, K_V, F_FP)      \
  X(mn##_x2h, K_V, F_FP16) X(mn##_x2s, K_V, F_FP) X(mn##_x2d, K_V, F_FP)
#define F2I(X, mn)                                                            \
  X(mn##_h2w, K_X, F_FP16) X(mn##_h2x, K_X, F_FP16)                           \
  X(mn##_s2w, K_X, F_FP) X(mn##_s2x, K_X, F_FP)                               \
  X(mn##_d2w, K_X, F_FP) X(mn##_d2x, K_X, F_FP)
#define OPS(X)                                                                \
  HSD(X, fadd, K_V) HSD(X, fsub, K_V) HSD(X, fmul, K_V) HSD(X, fdiv, K_V)     \
  HSD(X, fnmul, K_V) HSD(X, fsqrt, K_V)                                       \
  HSD(X, fmadd, K_V) HSD(X, fmsub, K_V) HSD(X, fnmadd, K_V) HSD(X, fnmsub, K_V)\
  HSD(X, fneg, K_V) HSD(X, fabs, K_V)                                         \
  HSD(X, fmin, K_V) HSD(X, fmax, K_V) HSD(X, fminnm, K_V) HSD(X, fmaxnm, K_V) \
  HSD(X, fcmp, K_N) HSD(X, fcmpe, K_N)                                        \
  X(fcvt_h2s, K_V, F_FP) X(fcvt_h2d, K_V, F_FP) X(fcvt_s2h, K_V, F_FP)        \
  X(fcvt_s2d, K_V, F_FP) X(fcvt_d2h, K_V, F_FP) X(fcvt_d2s, K_V, F_FP)        \
  I2F(X, scvtf) I2F(X, ucvtf)                                                 \
  F2I(X, fcvtzs) F2I(X, fcvtzu) F2I(X, fcvtns) F2I(X, fcvtnu)                 \
  F2I(X, fcvtas) F2I(X, fcvtau) F2I(X, fcvtms) F2I(X, fcvtmu)                 \
  F2I(X, fcvtps) F2I(X, fcvtpu)                                               \
  X(bfcvt, K_V, F_BF16)                                                       \
  HSD(X, frintn, K_V) HSD(X, frinta, K_V) HSD(X, frintp, K_V)                 \
  HSD(X, frintm, K_V) HSD(X, frintz, K_V) HSD(X, frinti, K_V)                 \
  HSD(X, frintx, K_V)                                                         \
  X(frint32z_s, K_V, F_FRINTTS) X(frint32z_d, K_V, F_FRINTTS)                 \
  X(frint32x_s, K_V, F_FRINTTS) X(frint32x_d, K_V, F_FRINTTS)                 \
  X(frint64z_s, K_V, F_FRINTTS) X(frint64z_d, K_V, F_FRINTTS)                 \
  X(frint64x_s, K_V, F_FRINTTS) X(frint64x_d, K_V, F_FRINTTS)

#define DECL(n, k, f) extern void a64_##n(struct a64_io *); extern const char a64_##n##_insn[];
OPS(DECL)

/* insn: the address of the instruction under test (label a64_<op>_insn),
 * the only PC at which a SIGFPE is accepted as this op's trap. */
struct entry { const char *name; stub_t fn; const char *insn; enum kind kind; enum feat feat; };
#define ENT(n, k, f) { #n, a64_##n, a64_##n##_insn, k, f },
static const struct entry table[] = { OPS(ENT) };
#define NTABLE (sizeof table / sizeof table[0])

/* ---- CPU features ---- */

static unsigned long hwcap, hwcap2;
static int have_fp16, have_bf16, have_afp, have_frintts;
static int run_cpu = -1;    /* the CPU this process is pinned to */
static uint32_t trap_mask;  /* trap enable bits that stick when written */
static int traps_no_cause;   /* enables stick, but a trap arrives as FPE_FLTUNK: see
                                probe_trap_cause */

static int feat_ok(enum feat f) {
  /* FEAT_FP: checked at startup */
  return f == F_FP ? 1 : f == F_FP16 ? have_fp16 : f == F_BF16 ? have_bf16 : have_frintts;
}

static inline uint64_t get_fpcr(void) {
  uint64_t v; __asm__ volatile("mrs %0, fpcr" : "=r"(v)); return v;
}
static inline void set_fpcr(uint64_t v) {
  __asm__ volatile("msr fpcr, %0\n\tisb" : : "r"(v) : "memory");
}
static inline uint64_t get_fpsr(void) {
  uint64_t v; __asm__ volatile("mrs %0, fpsr" : "=r"(v)); return v;
}
static inline void set_fpsr(uint64_t v) {
  __asm__ volatile("msr fpsr, %0" : : "r"(v) : "memory");
}

/* Write each trap enable bit on its own and keep those that read back set.
 * No floating-point instruction runs while a bit is set. */
static uint32_t probe_traps(void) {
  static const uint32_t bits[] = { FPCR_IOE, FPCR_DZE, FPCR_OFE, FPCR_UFE, FPCR_IXE, FPCR_IDE };
  uint64_t saved = get_fpcr();
  uint32_t m = 0;
  for (size_t i = 0; i < sizeof bits / sizeof bits[0]; i++) {
    set_fpcr((saved & ~(uint64_t)(FPCR_TRAPS | FPCR_AFP)) | bits[i]);
    if (get_fpcr() & bits[i]) m |= bits[i];
    set_fpcr(saved);
  }
  return m;
}

static void trap_names(uint32_t m, char *buf, size_t n) {
  static const struct { uint32_t bit; const char *name; } t[] = {
    { FPCR_IOE, "IOE" }, { FPCR_DZE, "DZE" }, { FPCR_OFE, "OFE" },
    { FPCR_UFE, "UFE" }, { FPCR_IXE, "IXE" }, { FPCR_IDE, "IDE" } };
  buf[0] = 0;
  for (size_t i = 0; i < 6; i++)
    if (m & t[i].bit) {
      size_t l = strlen(buf);
      snprintf(buf + l, n - l, "%s%s", l ? "," : "", t[i].name);
    }
  if (!buf[0]) snprintf(buf, n, "none");
}

/* Pin the process to the CPU it is running on (within the affinity mask
 * the launcher gave it), so that one MIDR and one trap mask describe every
 * result.  Returns the CPU, or -1 (with a notice) if pinning failed. */
static int pin_cpu(void) {
  int cpu = sched_getcpu();
  if (cpu < 0) return -1;
  cpu_set_t set;
  CPU_ZERO(&set);
  CPU_SET(cpu, &set);
  if (sched_setaffinity(0, sizeof set, &set) != 0) return -1;
  /* the call migrates us if needed; confirm */
  return sched_getcpu() == cpu ? cpu : -1;
}

/* MIDR_EL1 of CPU `cpu` as Linux reports it: sysfs if present, else the
 * matching "processor" block of /proc/cpuinfo (revision in decimal, the
 * other fields in hex, as Linux prints them). */
static uint64_t read_midr(int cpu) {
  char path[96];
  snprintf(path, sizeof path, "/sys/devices/system/cpu/cpu%d/regs/identification/midr_el1",
           cpu < 0 ? 0 : cpu);
  FILE *f = fopen(path, "r");
  unsigned long long v = 0;
  if (f) {
    int ok = fscanf(f, "%llx", &v) == 1;
    fclose(f);
    if (ok) return v;
  }
  f = fopen("/proc/cpuinfo", "r");
  if (!f) return 0;
  char line[256];
  unsigned impl = 0, var = 0, part = 0, rev = 0, arch = 0xf, got = 0;
  int cur = -1, want = cpu < 0 ? 0 : cpu;
  while (fgets(line, sizeof line, f)) {
    unsigned x;
    if (sscanf(line, "processor : %u", &x) == 1) { if (cur == want) break; cur = (int)x; continue; }
    if (cur != want) continue;
    if (sscanf(line, "CPU implementer : %x", &x) == 1) { impl = x; got |= 1; }
    else if (sscanf(line, "CPU variant : %x", &x) == 1) { var = x; got |= 2; }
    else if (sscanf(line, "CPU part : %x", &x) == 1) { part = x; got |= 4; }
    else if (sscanf(line, "CPU revision : %u", &x) == 1) { rev = x; got |= 8; }
  }
  fclose(f);
  if (!(got & 1)) return 0;
  return ((uint64_t)impl << 24) | ((uint64_t)var << 20) | ((uint64_t)arch << 16) |
         ((uint64_t)part << 4) | rev;
}

static void print_cpu(FILE *out, const char *prefix) {
  uint64_t midr = read_midr(run_cpu);
  char tn[64];
  trap_names(trap_mask, tn, sizeof tn);
  fprintf(out,
          "%scpu=%d midr=%llx implementer=%02x part=%03x variant=%x revision=%x "
          "hwcap=%lx hwcap2=%lx fp=1 fphp=%d asimdhp=%d bf16=%d afp=%d frintts=%d "
          "traps=%04x(%s)\n",
          prefix, run_cpu, (unsigned long long)midr, (unsigned)(midr >> 24) & 0xff,
          (unsigned)(midr >> 4) & 0xfff, (unsigned)(midr >> 20) & 0xf,
          (unsigned)midr & 0xf, hwcap, hwcap2, have_fp16,
          !!(hwcap & HWCAP_ASIMDHP), have_bf16, have_afp, have_frintts, trap_mask, tn);
}

static void startup_notices(void) {
  print_cpu(stderr, "a64float-hw: cpu ");
  if (run_cpu < 0)
    fprintf(stderr, "a64float-hw: notice: could not pin to one CPU; the MIDR shown is cpu0's "
                    "and may not be the CPU that runs every test\n");
  if (!have_fp16)
    fprintf(stderr, "a64float-hw: notice: FEAT_FP16 absent (no HWCAP_FPHP); skipping the "
                    "half-precision arithmetic, compares, half-source integer conversions "
                    "and scvtf/ucvtf to half (fcvt to and from half still runs)\n");
  if (!have_bf16)
    fprintf(stderr, "a64float-hw: notice: FEAT_BF16 absent (no HWCAP2_BF16); skipping bfcvt\n");
  if (!have_frintts)
    fprintf(stderr, "a64float-hw: notice: FEAT_FRINTTS absent (no HWCAP2_FRINT); skipping "
                    "frint32z, frint32x, frint64z and frint64x\n");
  if (traps_no_cause)
    fprintf(stderr, "a64float-hw: notice: FPCR trap enables stick, but a trapped exception "
                    "arrives with si_code FPE_FLTUNK (the kernel names no cause: ESR_ELx.TFV "
                    "is 0, where AArch64.FPTrappedException sets it to 1 for a scalar "
                    "instruction); trapped-exception requests are reported as unsupported "
                    "(U traps)\n");
  else if (!trap_mask)
    fprintf(stderr, "a64float-hw: notice: floating-point trapping unsupported (no FPCR trap "
                    "enable bit sticks); trapped-exception requests are reported as "
                    "unsupported (U traps)\n");
  else if (trap_mask != FPCR_TRAPS) {
    char tn[64];
    trap_names(trap_mask, tn, sizeof tn);
    fprintf(stderr, "a64float-hw: notice: only some trap enables stick (%s); others are "
                    "reported as unsupported\n", tn);
  }
}

/* ---- execution and the SIGFPE path ---- */

/* The signal frame's FPSIMD record (Linux arch/arm64/include/uapi/asm/
 * sigcontext.h), declared here to avoid mixing kernel and libc headers. */
struct ctx_head { uint32_t magic, size; };
struct fpsimd_rec { struct ctx_head head; uint32_t fpsr, fpcr; __uint128_t vregs[32]; };
#define FPSIMD_MAGIC_ 0x46508001u

static sigjmp_buf fault_env;
static volatile uint64_t fault_dest, fault_fpsr;
static volatile int fault_code;
static volatile enum kind fault_kind;
static const char *volatile fault_insn;  /* non-NULL while a stub runs */
static uint64_t saved_fpcr, saved_fpsr;

static int is_fp_trap_code(int code) {
  switch (code) {
  case FPE_FLTDIV: case FPE_FLTOVF: case FPE_FLTUND: case FPE_FLTRES: case FPE_FLTINV:
#ifdef FPE_FLTUNK
  case FPE_FLTUNK:
#endif
    return 1;
  default: return 0;
  }
}

static void die_signal(const char *msg) {
  /* async-signal-safe: write(2) and _exit(2) only */
  static const char pre[] = "a64float-hw: fatal: unexpected SIGFPE (";
  if (write(2, pre, sizeof pre - 1) < 0 || write(2, msg, strlen(msg)) < 0 ||
      write(2, "); no reply can be trusted\n", 27) < 0) _exit(4);
  _exit(4);
}

/* A SIGFPE is a test outcome only if a stub is active, the code is a
 * synchronous floating-point exception, sent by the kernel, and the saved
 * PC is that stub's instruction under test.  Anything else is fatal: an
 * oracle must not turn a stray signal into an answer. */
static void on_sigfpe(int sig, siginfo_t *si, void *ctx) {
  (void)sig;
  ucontext_t *uc = (ucontext_t *)ctx;
  const char *insn = fault_insn;
  if (!insn) die_signal("no stub active");
  if (si->si_code <= 0 || !is_fp_trap_code(si->si_code)) die_signal("not a floating-point trap code");
  if ((uintptr_t)uc->uc_mcontext.pc != (uintptr_t)insn) die_signal("PC is not the instruction under test");
  const struct fpsimd_rec *fp = NULL;
  size_t off = 0, lim = sizeof uc->uc_mcontext.__reserved;
  while (off + sizeof(struct ctx_head) <= lim) {
    const struct ctx_head *h = (const void *)(uc->uc_mcontext.__reserved + off);
    if (h->magic == 0 || h->size == 0) break;
    if (h->magic == FPSIMD_MAGIC_) { fp = (const void *)h; break; }
    off += h->size;
  }
  fault_code = si->si_code;
  fault_fpsr = fp ? fp->fpsr : ~0ull;
  if (fault_kind == K_X) fault_dest = uc->uc_mcontext.regs[0];
  else if (fault_kind == K_N) fault_dest = (uc->uc_mcontext.pstate >> 28) & 0xf;
  else fault_dest = fp ? (uint64_t)fp->vregs[0] : ~0ull;
  fault_insn = NULL;
  siglongjmp(fault_env, 1);
}

static const char *fpe_name(int code) {
  switch (code) {
  case FPE_FLTINV: return "inv";
  case FPE_FLTDIV: return "div";
  case FPE_FLTOVF: return "ovf";
  case FPE_FLTUND: return "und";
  case FPE_FLTRES: return "res";
#ifdef FPE_FLTUNK
  case FPE_FLTUNK: return "unk";
#endif
  default: return "other";
  }
}

enum status { ST_OK, ST_FAULT, ST_UNSUP, ST_ERR };
struct outcome {
  enum status st;
  uint64_t result, fpsr, fpcr_rb;
  const char *why;   /* ST_UNSUP / ST_ERR reason */
  int code;          /* ST_FAULT: si_code */
};

/* Check that a request can run here; on failure fill in *o and return 1. */
static int validate(const struct entry *e, uint64_t fpcr, uint64_t fpsr_in, struct outcome *o) {
  if (!feat_ok(e->feat)) { o->st = ST_UNSUP; o->why = feat_name[e->feat]; return 1; }
  if (fpcr & ~(uint64_t)FPCR_OK) { o->st = ST_ERR; o->why = "bad-fpcr"; return 1; }
  if ((fpcr & FPCR_FZ16) && !have_fp16) { o->st = ST_UNSUP; o->why = "no-fp16"; return 1; }
  if (fpsr_in & ~(uint64_t)FPSR_OK) { o->st = ST_ERR; o->why = "bad-fpsr"; return 1; }
  if (fpcr & FPCR_TRAPS & ~(uint64_t)trap_mask) { o->st = ST_UNSUP; o->why = "traps"; return 1; }
  return 0;
}

/* Validate a request and execute it.  Kept out of line, with its state in
 * statics, so that no caller locals live across sigsetjmp. */
static __attribute__((noinline)) struct outcome execute(const struct entry *e, uint64_t fpcr,
                                                        uint64_t a, uint64_t b, uint64_t c,
                                                        uint64_t fpsr_in, uint64_t pre) {
  static struct a64_io io;
  static struct outcome o;
  memset(&o, 0, sizeof o);
  if (validate(e, fpcr, fpsr_in, &o)) return o;
  io.a = a; io.b = b; io.c = c; io.pre = pre; io.fpcr = fpcr; io.fpsr_in = fpsr_in;
  io.result = io.fpsr_out = io.fpcr_rb = 0;
  saved_fpcr = get_fpcr();
  saved_fpsr = get_fpsr();
  fault_kind = e->kind;
  if (sigsetjmp(fault_env, 1) == 0) {
    fault_insn = e->insn;
    e->fn(&io);
    fault_insn = NULL;
    o.st = ST_OK; o.result = io.result; o.fpsr = io.fpsr_out;
    if (get_fpcr() != saved_fpcr || get_fpsr() != saved_fpsr) {
      /* the stub must hand back the caller's FPCR and FPSR unchanged */
      set_fpcr(saved_fpcr); set_fpsr(saved_fpsr);
      o.st = ST_ERR; o.why = "fpcr-restore";
      return o;
    }
  } else {
    set_fpcr(saved_fpcr);
    set_fpsr(saved_fpsr);
    o.st = ST_FAULT; o.result = fault_dest; o.fpsr = fault_fpsr; o.code = fault_code;
  }
  o.fpcr_rb = io.fpcr_rb;
  /* FPCR must read back exactly as requested: AH, FIZ and NEP zero, and
   * the control and trap bits as written. */
  if ((io.fpcr_rb & FPCR_AFP) || ((io.fpcr_rb ^ fpcr) & FPCR_CTRL)) {
    o.st = ST_ERR; o.why = "fpcr-readback";
  } else if ((io.fpcr_rb ^ fpcr) & FPCR_TRAPS) {
    o.st = ST_UNSUP; o.why = "traps";
  }
  return o;
}

static void print_outcome(const struct entry *e, const struct outcome *o) {
  switch (o->st) {
  case ST_OK:
    printf("R %llx %llx\n", (unsigned long long)o->result, (unsigned long long)o->fpsr);
    break;
  case ST_FAULT:
    printf("F %s %llx %llx %s\n", kind_name[e->kind], (unsigned long long)o->result,
           (unsigned long long)o->fpsr, fpe_name(o->code));
    break;
  case ST_UNSUP:
    printf("U %s %s\n", o->why, e->name);
    break;
  case ST_ERR:
    if (strcmp(o->why, "fpcr-readback") == 0)
      printf("E fpcr-readback %s %llx\n", e->name, (unsigned long long)o->fpcr_rb);
    else
      printf("E %s %s\n", o->why, e->name);
    break;
  }
  fflush(stdout);
}

static const struct entry *lookup(const char *name) {
  for (size_t i = 0; i < NTABLE; i++)
    if (strcmp(name, table[i].name) == 0) return &table[i];
  return NULL;
}

/* A scalar instruction's trap names its exception (AArch64.FPTrappedException:
 * TFV = 1, and Linux then gives FPE_FLTDIV and the like).  Some machines take the
 * trap but leave TFV at 0, and Linux reports FPE_FLTUNK, so the cause a trapped
 * request reports could not be checked; seen on A64FX (MIDR 461f0010, kernel
 * 4.18.0-348.el8_5).  One divide-by-zero trap decides: on such a machine every
 * trapped-exception request is reported as unsupported, as on a machine where no
 * trap enable sticks, so it is counted as not covered rather than as a mismatch. */
static int probe_trap_cause(void) {
  if (!(trap_mask & FPCR_DZE)) return 0;
  const struct entry *e = lookup("fdiv_s");
  if (!e) return 0;
  struct outcome o = execute(e, FPCR_DZE, 0x3f800000, 0, 0, 0, DEFAULT_PRE);
  return o.st == ST_FAULT && o.code == FPE_FLTUNK;
}

/* ---- exhaustive sweep (binary output) ---- */

static unsigned char sweep_buf[16 * 4096];
static size_t sweep_k;

static void put_le(unsigned char *p, uint64_t v, int n) {
  for (int i = 0; i < n; i++) p[i] = (unsigned char)(v >> (8 * i));
}

static void sweep_emit(uint64_t r, uint32_t fpsr, uint32_t status) {
  put_le(sweep_buf + sweep_k, r, 8);
  put_le(sweep_buf + sweep_k + 8, fpsr, 4);
  put_le(sweep_buf + sweep_k + 12, status, 4);
  sweep_k += 16;
  if (sweep_k == sizeof sweep_buf) { fwrite(sweep_buf, 1, sweep_k, stdout); sweep_k = 0; }
}

static void sweep(const struct entry *e, uint64_t fpcr, uint64_t start, uint64_t count,
                  uint64_t pre, uint64_t fpsr_in, int pair) {
  sweep_k = 0;
  for (uint64_t i = 0; i < count; i++) {
    uint64_t x = start + i;
    struct outcome o = pair ? execute(e, fpcr, x & 0xFFFF, (x >> 16) & 0xFFFF, 0, fpsr_in, pre)
                            : execute(e, fpcr, x, 0, 0, fpsr_in, pre);
    if (o.st != ST_OK && o.st != ST_FAULT) {
      /* validated before the loop, so only a readback or restore failure
       * gets here; the stream is cut short, which a client sees as EOF */
      fprintf(stderr, "a64float-hw: sweep %s: %s at %llx\n", e->name, o.why,
              (unsigned long long)(start + i));
      exit(3);
    }
    sweep_emit(o.result, (uint32_t)o.fpsr, o.st == ST_FAULT);
  }
  if (sweep_k) fwrite(sweep_buf, 1, sweep_k, stdout);
}

/* ---- known-answer self-check ---- */

/* Each case was derived by hand from the Arm ARM pseudocode (DDI 0487:
 * FPUnpackBase, FPProcessNaNs/FPProcessNaNs3, FPRoundBase, FPMulAdd,
 * FPMin/FPMax, FPMinNum/FPMaxNum, FPCompare, FPToFixed, FPConvert,
 * FPConvertBF) and IEEE 754-2019; see tests/hw/a64/README.md.  Results are
 * the full 64-bit destination (an H/S write zeroes the upper bits, a W
 * write zero-extends); fpsr is the whole FPSR afterwards.  A trap case
 * expects a fault leaving the preloaded destination; it is reported as
 * UNSUPPORTED where its trap enable bits do not stick. */
#define RN 0x000000u
#define RP 0x400000u
#define RM 0x800000u
#define RZ 0xC00000u
struct kat {
  const char *what, *op;
  uint32_t fpcr;
  uint64_t a, b, c, fpsr_in, r, fpsr;
  int fault;   /* 0, or the si_code the trap must report */
};
static const struct kat kats[] = {
  /* NaN selection: signalling before quiet, first before second */
  { "sNaN (2nd) beats qNaN (1st)", "fadd_s", RN, 0x7fc00002, 0x7f800001, 0, 0, 0x7fc00001, FPSR_IOC, 0 },
  { "two sNaNs: the first, quieted", "fadd_s", RN, 0xff800005, 0x7f800001, 0, 0, 0xffc00005, FPSR_IOC, 0 },
  { "two qNaNs: the first, no flags", "fadd_s", RN, 0x7fc00002, 0xffc00003, 0, 0, 0x7fc00002, 0, 0 },
  { "sNaN (2nd) beats qNaN, double", "fmul_d", RN, 0x7ff8000000000002, 0x7ff0000000000001, 0, 0, 0x7ff8000000000001, FPSR_IOC, 0 },
  { "sNaN (2nd) beats qNaN, half", "fsub_h", RN, 0x7e02, 0x7c01, 0, 0, 0x7e01, FPSR_IOC, 0 },
  /* fused: FPProcessNaNs3 order Va, Vn, Vm; sign changes first */
  { "fused: sNaN factor beats qNaN addend", "fmadd_s", RN, 0x7f800001, 0x3f800000, 0x7fc00003, 0, 0x7fc00001, FPSR_IOC, 0 },
  { "fused: quiet order Va first", "fmadd_s", RN, 0x7fc00001, 0x7fc00002, 0x7fc00003, 0, 0x7fc00003, 0, 0 },
  { "fused: signalling order Va first", "fmadd_d", RN, 0x7ff0000000000001, 0x7ff0000000000002, 0x7ff0000000000003, 0, 0x7ff8000000000003, FPSR_IOC, 0 },
  { "fmsub negates the Vn NaN", "fmsub_s", RN, 0x7fc00001, 0x3f800000, 0x3f800000, 0, 0xffc00001, 0, 0 },
  { "fnmadd negates the Va NaN", "fnmadd_s", RN, 0x3f800000, 0x3f800000, 0x7fc00003, 0, 0xffc00003, 0, 0 },
  /* 0 x inf + qNaN */
  { "0*inf+qNaN: default NaN, IOC", "fmadd_s", RN, 0x00000000, 0x7f800000, 0x7fc00003, 0, 0x7fc00000, FPSR_IOC, 0 },
  { "inf*(-0)+(-qNaN): default NaN, IOC", "fmadd_d", RN, 0x7ff0000000000000, 0x8000000000000000, 0xfff8000000000005, 0, 0x7ff8000000000000, FPSR_IOC, 0 },
  { "0*inf+sNaN: addend quieted, IOC", "fmadd_s", RN, 0x00000000, 0x7f800000, 0x7f800003, 0, 0x7fc00003, FPSR_IOC, 0 },
  /* min/max */
  { "fminnm(qNaN, 1.0) = 1.0", "fminnm_s", RN, 0x7fc00002, 0x3f800000, 0, 0, 0x3f800000, 0, 0 },
  { "fmaxnm(1.0, qNaN) = 1.0, double", "fmaxnm_d", RN, 0x3ff0000000000000, 0x7ff8000000000001, 0, 0, 0x3ff0000000000000, 0, 0 },
  { "fmin(qNaN, 1.0) = qNaN", "fmin_s", RN, 0x7fc00002, 0x3f800000, 0, 0, 0x7fc00002, 0, 0 },
  { "fminnm(sNaN, 1.0): quieted sNaN, IOC", "fminnm_s", RN, 0x7f800001, 0x3f800000, 0, 0, 0x7fc00001, FPSR_IOC, 0 },
  { "FZ: fminnm(qNaN, +subnormal) = +0, IDC", "fminnm_s", FPCR_FZ, 0x7fc00000, 0x00000001, 0, 0, 0x00000000, FPSR_IDC, 0 },
  { "fmin(-0, +0) = -0", "fmin_s", RN, 0x80000000, 0x00000000, 0, 0, 0x80000000, 0, 0 },
  { "fmax(-0, +0) = +0", "fmax_s", RN, 0x80000000, 0x00000000, 0, 0, 0x00000000, 0, 0 },
  /* float to integer */
  { "fcvtzs(NaN) to W = 0, IOC", "fcvtzs_s2w", RN, 0x7fc00000, 0, 0, 0, 0, FPSR_IOC, 0 },
  { "fcvtzs(2^40) to W = INT32_MAX, IOC", "fcvtzs_d2w", RN, 0x4270000000000000, 0, 0, 0, 0x7fffffff, FPSR_IOC, 0 },
  { "fcvtzu(-0.5) = 0, IXC only", "fcvtzu_s2w", RN, 0xbf000000, 0, 0, 0, 0, FPSR_IXC, 0 },
  { "fcvtzs(-2^63) to X exact", "fcvtzs_s2x", RN, 0xdf000000, 0, 0, 0, 0x8000000000000000, 0, 0 },
  { "fcvtzu(-1.0) to X = 0, IOC", "fcvtzu_d2x", RN, 0xbff0000000000000, 0, 0, 0, 0, FPSR_IOC, 0 },
  { "fcvtns(2.5) = 2, IXC", "fcvtns_s2w", RN, 0x40200000, 0, 0, 0, 2, FPSR_IXC, 0 },
  { "fcvtas(2.5) = 3, IXC", "fcvtas_s2w", RN, 0x40200000, 0, 0, 0, 3, FPSR_IXC, 0 },
  { "fcvtms(-2.5) to W = -3 zero-extended", "fcvtms_d2w", RN, 0xc004000000000000, 0, 0, 0, 0xfffffffd, FPSR_IXC, 0 },
  { "fcvtps(-2.5) to X = -2", "fcvtps_s2x", RN, 0xc0200000, 0, 0, 0, 0xfffffffffffffffe, FPSR_IXC, 0 },
  { "fcvtzs(-1.0) to W zero-extends", "fcvtzs_s2w", RN, 0xbf800000, 0, 0, 0, 0xffffffff, 0, 0 },
  { "fcvtzs(-inf half) to X = INT64_MIN, IOC", "fcvtzs_h2x", RN, 0xfc00, 0, 0, 0, 0x8000000000000000, FPSR_IOC, 0 },
  { "fcvtzu(65504 half) to W", "fcvtzu_h2w", RN, 0x7bff, 0, 0, 0, 0xffe0, 0, 0 },
  { "fcvtnu(2^32-0.5): rounded 2^32 saturates, IOC only", "fcvtnu_d2w", RN, 0x41effffffff00000, 0, 0, 0, 0xffffffff, FPSR_IOC, 0 },
  { "fcvtzu(2^32-0.5) = UINT32_MAX, IXC", "fcvtzu_d2w", RN, 0x41effffffff00000, 0, 0, 0, 0xffffffff, FPSR_IXC, 0 },
  { "fcvtzs(-2^31-0.5) to W = INT32_MIN, IXC", "fcvtzs_d2w", RN, 0xc1e0000000100000, 0, 0, 0, 0x80000000, FPSR_IXC, 0 },
  { "fcvtms(-2^31-0.5) to W saturates, IOC", "fcvtms_d2w", RN, 0xc1e0000000100000, 0, 0, 0, 0x80000000, FPSR_IOC, 0 },
  /* flushing and tininess */
  { "FZ output flush: +0, UFC, no IXC", "fmul_s", FPCR_FZ, 0x0d800001, 0x30800000, 0, 0, 0x00000000, FPSR_UFC, 0 },
  { "same without FZ: subnormal, UFC|IXC", "fmul_s", RN, 0x0d800001, 0x30800000, 0, 0, 0x00080000, FPSR_UFC | FPSR_IXC, 0 },
  { "tininess before rounding: fmadd(2^-126,-2^-26,2^-126)", "fmadd_s", RN, 0x00800000, 0xb2800000, 0x00800000, 0, 0x00800000, FPSR_UFC | FPSR_IXC, 0 },
  { "FZ: tiny before rounding is flushed", "fmadd_s", FPCR_FZ, 0x00800000, 0xb2800000, 0x00800000, 0, 0x00000000, FPSR_UFC, 0 },
  { "FZ input flush: 1/subnormal = inf, IDC|DZC", "fdiv_s", FPCR_FZ, 0x3f800000, 0x00000001, 0, 0, 0x7f800000, FPSR_IDC | FPSR_DZC, 0 },
  { "FZ16 input flush: no IDC", "fadd_h", FPCR_FZ16, 0x0001, 0x0000, 0, 0, 0x0000, 0, 0 },
  { "FZ does not flush half", "fadd_h", FPCR_FZ, 0x0001, 0x0000, 0, 0, 0x0001, 0, 0 },
  { "fcvt ignores FZ16", "fcvt_h2s", FPCR_FZ16, 0x0001, 0, 0, 0, 0x33800000, 0, 0 },
  { "FZ: fcmp(+subnormal, 0) equal, IDC", "fcmp_s", FPCR_FZ, 0x00000001, 0x00000000, 0, 0, 0x6, FPSR_IDC, 0 },
  /* DN and the sign-bit operations */
  { "DN: sNaN gives default NaN, IOC", "fadd_s", FPCR_DN, 0x7f800001, 0x3f800000, 0, 0, 0x7fc00000, FPSR_IOC, 0 },
  { "DN: qNaN gives default NaN", "fmul_d", FPCR_DN, 0xfff8000000000123, 0x3ff0000000000000, 0, 0, 0x7ff8000000000000, 0, 0 },
  { "DN: fnmul negates after, sign 1", "fnmul_s", FPCR_DN, 0x7fc00002, 0x3f800000, 0, 0, 0xffc00000, 0, 0 },
  { "fneg(sNaN): sign only, no flags", "fneg_s", RN, 0x7f800001, 0, 0, 0, 0xff800001, 0, 0 },
  { "fneg(sNaN) under DN: sign only", "fneg_d", FPCR_DN, 0x7ff0000000000001, 0, 0, 0, 0xfff0000000000001, 0, 0 },
  { "fabs(-sNaN) half: sign only", "fabs_h", RN, 0xfc01, 0, 0, 0, 0x7c01, 0, 0 },
  /* fcvt, AHP */
  { "AHP: qNaN to half = +0, IOC", "fcvt_s2h", FPCR_AHP, 0x7fc00000, 0, 0, 0, 0x0000, FPSR_IOC, 0 },
  { "AHP: -sNaN double to half = -0, IOC", "fcvt_d2h", FPCR_AHP, 0xfff0000000000001, 0, 0, 0, 0x8000, FPSR_IOC, 0 },
  { "AHP+DN: NaN still gives signed zero", "fcvt_s2h", FPCR_AHP | FPCR_DN, 0xffc00001, 0, 0, 0, 0x8000, FPSR_IOC, 0 },
  { "AHP: +inf to half = max, IOC", "fcvt_s2h", FPCR_AHP, 0x7f800000, 0, 0, 0, 0x7fff, FPSR_IOC, 0 },
  { "AHP: half exponent 31 is finite (2^16)", "fcvt_h2s", FPCR_AHP, 0x7c00, 0, 0, 0, 0x47800000, 0, 0 },
  { "fcvt sNaN single to double: quieted, IOC", "fcvt_s2d", RN, 0x7f800001, 0, 0, 0, 0x7ff8000020000000, FPSR_IOC, 0 },
  { "fcvt qNaN double to single: low bits dropped", "fcvt_d2s", RN, 0x7ff8000020000001, 0, 0, 0, 0x7fc00001, 0, 0 },
  { "fcvt sNaN half to double: quieted, IOC", "fcvt_h2d", RN, 0x7c01, 0, 0, 0, 0x7ff8040000000000, FPSR_IOC, 0 },
  { "fcvt DN: sNaN to half = default NaN, IOC", "fcvt_s2h", FPCR_DN, 0x7f800001, 0, 0, 0, 0x7e00, FPSR_IOC, 0 },
  /* compares (result = NZCV) */
  { "fcmp(qNaN, 1) unordered, no IOC", "fcmp_s", RN, 0x7fc00000, 0x3f800000, 0, 0, 0x3, 0, 0 },
  { "fcmpe(qNaN, 1) unordered, IOC", "fcmpe_s", RN, 0x7fc00000, 0x3f800000, 0, 0, 0x3, FPSR_IOC, 0 },
  { "fcmp(sNaN, 1) unordered, IOC", "fcmp_d", RN, 0x7ff0000000000001, 0x3ff0000000000000, 0, 0, 0x3, FPSR_IOC, 0 },
  { "fcmp(1, 2) less", "fcmp_d", RN, 0x3ff0000000000000, 0x4000000000000000, 0, 0, 0x8, 0, 0 },
  { "fcmp(-0, +0) equal", "fcmp_s", RN, 0x80000000, 0x00000000, 0, 0, 0x6, 0, 0 },
  { "fcmpe(2, 1) half greater", "fcmpe_h", RN, 0x4000, 0x3c00, 0, 0, 0x2, 0, 0 },
  /* integer to float */
  { "scvtf(2^24+1) to single: tie to even", "scvtf_w2s", RN, 0x01000001, 0, 0, 0, 0x4b800000, FPSR_IXC, 0 },
  { "ucvtf(2^64-1) to double = 2^64", "ucvtf_x2d", RN, 0xffffffffffffffff, 0, 0, 0, 0x43f0000000000000, FPSR_IXC, 0 },
  { "scvtf(65520) to half overflows, OFC|IXC", "scvtf_w2h", RN, 0xfff0, 0, 0, 0, 0x7c00, FPSR_OFC | FPSR_IXC, 0 },
  { "scvtf W reads only 32 bits", "scvtf_w2d", RN, 0xffffffff80000000, 0, 0, 0, 0xc1e0000000000000, 0, 0 },
  { "ucvtf(2^32-1) to single = 2^32", "ucvtf_w2s", RN, 0xffffffff, 0, 0, 0, 0x4f800000, FPSR_IXC, 0 },
  /* bfcvt */
  { "bfcvt tie to even (down)", "bfcvt", RN, 0x3f808000, 0, 0, 0, 0x3f80, FPSR_IXC, 0 },
  { "bfcvt tie to even (up)", "bfcvt", RN, 0x3f818000, 0, 0, 0, 0x3f82, FPSR_IXC, 0 },
  { "bfcvt sNaN: quieted, IOC", "bfcvt", RN, 0x7f810000, 0, 0, 0, 0x7fc1, FPSR_IOC, 0 },
  /* arithmetic specials, rounding, overflow */
  { "fsqrt(-0) = -0", "fsqrt_s", RN, 0x80000000, 0, 0, 0, 0x80000000, 0, 0 },
  { "fsqrt(-1) = default NaN, IOC", "fsqrt_d", RN, 0xbff0000000000000, 0, 0, 0, 0x7ff8000000000000, FPSR_IOC, 0 },
  { "fdiv(0, 0) half = default NaN, IOC", "fdiv_h", RN, 0x0000, 0x0000, 0, 0, 0x7e00, FPSR_IOC, 0 },
  { "fdiv(1, 0) = inf, DZC", "fdiv_s", RN, 0x3f800000, 0x00000000, 0, 0, 0x7f800000, FPSR_DZC, 0 },
  { "overflow, RN: inf, OFC|IXC", "fmul_s", RN, 0x7f000000, 0x40000000, 0, 0, 0x7f800000, FPSR_OFC | FPSR_IXC, 0 },
  { "overflow, RZ: max, OFC|IXC", "fmul_s", RZ, 0x7f000000, 0x40000000, 0, 0, 0x7f7fffff, FPSR_OFC | FPSR_IXC, 0 },
  { "x - x in RM = -0", "fsub_s", RM, 0x3f800000, 0x3f800000, 0, 0, 0x80000000, 0, 0 },
  { "fnmul in RP: rounded, then negated", "fnmul_s", RP, 0x3f800001, 0x3f800001, 0, 0, 0xbf800003, FPSR_IXC, 0 },
  /* cumulative flags: FPSR accumulates */
  { "FPSR accumulates: all flags in, exact op", "fadd_s", RN, 0x3f800000, 0x3f800000, 0, 0x9f, 0x40000000, 0x9f, 0 },
  { "FPSR accumulates: IXC in, IOC added", "fsqrt_s", RN, 0xbf800000, 0, 0, FPSR_IXC, 0x7fc00000, FPSR_IXC | FPSR_IOC, 0 },
  /* trapped exceptions (only where the trap enables stick) */
  { "trap DZE: fdiv(1,0), v0 unwritten", "fdiv_s", FPCR_DZE, 0x3f800000, 0x00000000, 0, 0, DEFAULT_PRE, 0, FPE_FLTDIV },
  { "trap IOE: fcvtzs(NaN), x0 unwritten", "fcvtzs_s2w", FPCR_IOE, 0x7fc00000, 0, 0, 0, DEFAULT_PRE, 0, FPE_FLTINV },
  { "trap IOE: fcmpe(qNaN), NZCV unwritten", "fcmpe_s", FPCR_IOE, 0x7fc00000, 0x00000000, 0, 0, DEFAULT_PRE & 0xf, 0, FPE_FLTINV },
  { "FZ with UFE: the flush takes no trap", "fmul_s", FPCR_FZ | FPCR_UFE, 0x0d800001, 0x30800000, 0, 0, 0x00000000, FPSR_UFC, 0 },
};
#define NKATS (sizeof kats / sizeof kats[0])

/* The caller's FPCR and FPSR survive an instruction run under different
 * settings.  The caller state is nonzero (RZ, FZ, DN, AHP, and FZ16 where
 * present; all cumulative flags and QC), and the instruction runs with
 * FPCR = 0 and FPSR = 0: fadd_s(1+2^-23, 2^-24) is a tie, giving
 * 3f800002 with IXC in RN, but 3f800001 under the caller's RZ, so the
 * result also shows that the requested FPCR, not the caller's, applied.
 * (execute() itself reports E fpcr-restore when the state changes; this
 * case checks again from outside.) */
static int restore_case(size_t n) {
  const uint64_t cfpcr = RZ | FPCR_FZ | FPCR_DN | FPCR_AHP | (have_fp16 ? FPCR_FZ16 : 0);
  const uint64_t cfpsr = 0x9f | FPSR_QC;
  const struct entry *e = lookup("fadd_s");
  uint64_t old_fpcr = get_fpcr(), old_fpsr = get_fpsr();
  set_fpcr(cfpcr);
  set_fpsr(cfpsr);
  struct outcome o = execute(e, 0, 0x3f800001, 0x33800000, 0, 0, DEFAULT_PRE);
  uint64_t after_fpcr = get_fpcr(), after_fpsr = get_fpsr();
  set_fpcr(old_fpcr);
  set_fpsr(old_fpsr);
  int ok = o.st == ST_OK && o.result == 0x3f800002 && o.fpsr == FPSR_IXC &&
           after_fpcr == cfpcr && after_fpsr == cfpsr;
  printf("K %s %zu caller FPCR/FPSR restored: fadd_s fpcr=0 a=3f800001 b=33800000 with caller "
         "fpcr=%llx fpsr=%llx -> %s %llx %llx, caller after fpcr=%llx fpsr=%llx%s\n",
         ok ? "PASS" : "FAIL", n, (unsigned long long)cfpcr, (unsigned long long)cfpsr,
         o.st == ST_OK ? "R" : (o.st == ST_ERR ? o.why : "?"), (unsigned long long)o.result,
         (unsigned long long)o.fpsr, (unsigned long long)after_fpcr,
         (unsigned long long)after_fpsr, ok ? "" : ", expected R 3f800002 10 and the caller state unchanged");
  return ok;
}

static int selfcheck(void) {
  unsigned pass = 0, fail = 0, skip = 0, unsup = 0;
  print_cpu(stdout, "K cpu ");
  for (size_t i = 0; i < NKATS; i++) {
    const struct kat *k = &kats[i];
    const struct entry *e = lookup(k->op);
    if (!e) { printf("K FAIL %zu %s: unknown op %s\n", i + 1, k->what, k->op); fail++; continue; }
    struct outcome o = execute(e, k->fpcr, k->a, k->b, k->c, k->fpsr_in, DEFAULT_PRE);
    char in[160];
    snprintf(in, sizeof in, "%s fpcr=%x a=%llx b=%llx c=%llx fpsr_in=%llx", k->op,
             k->fpcr, (unsigned long long)k->a, (unsigned long long)k->b,
             (unsigned long long)k->c, (unsigned long long)k->fpsr_in);
    if (o.st == ST_UNSUP) {
      int is_trap = strcmp(o.why, "traps") == 0;
      printf("K %s %zu %s: %s (%s)\n", is_trap ? "UNSUPPORTED" : "SKIP", i + 1, k->what, in, o.why);
      if (is_trap) unsup++; else skip++;
      continue;
    }
    if (o.st == ST_ERR) {
      printf("K FAIL %zu %s: %s -> error %s (fpcr read back %llx)\n", i + 1, k->what, in, o.why,
             (unsigned long long)o.fpcr_rb);
      fail++;
      continue;
    }
    int ok;
    char got[96], want[96];
    if (o.st == ST_FAULT)
      snprintf(got, sizeof got, "F %s %llx %llx %s", kind_name[e->kind],
               (unsigned long long)o.result, (unsigned long long)o.fpsr, fpe_name(o.code));
    else
      snprintf(got, sizeof got, "R %llx %llx", (unsigned long long)o.result,
               (unsigned long long)o.fpsr);
    if (k->fault) {
      /* the FPSR on a trap is IMPLEMENTATION DEFINED in part; not compared */
      ok = o.st == ST_FAULT && o.result == k->r && o.code == k->fault;
      snprintf(want, sizeof want, "F %s %llx * %s", kind_name[e->kind], (unsigned long long)k->r,
               fpe_name(k->fault));
    } else {
      ok = o.st == ST_OK && o.result == k->r && o.fpsr == k->fpsr;
      snprintf(want, sizeof want, "R %llx %llx", (unsigned long long)k->r,
               (unsigned long long)k->fpsr);
    }
    if (ok) { printf("K PASS %zu %s: %s -> %s\n", i + 1, k->what, in, got); pass++; }
    else { printf("K FAIL %zu %s: %s -> %s, expected %s\n", i + 1, k->what, in, got, want); fail++; }
  }
  if (restore_case(NKATS + 1)) pass++; else fail++;
  printf("K summary pass=%u fail=%u skip=%u unsupported=%u total=%zu\n", pass, fail, skip, unsup,
         (size_t)NKATS + 1);
  fflush(stdout);
  return fail == 0;
}

/* ---- main loop ---- */

/* FEAT_FP is a prerequisite.  This runs first in main, before any FPCR
 * access, and reports with write(2) only.  (The C library itself assumes
 * FP/SIMD on AArch64 Linux, so this is a clear diagnosis rather than a
 * promise to run on such a machine.) */
static void require_fp(void) {
  hwcap = getauxval(AT_HWCAP);
  if (!(hwcap & HWCAP_FP)) {
    static const char msg[] = "a64float-hw: FEAT_FP absent (no HWCAP_FP): the driver needs "
                              "the floating-point unit; exiting\n";
    if (write(2, msg, sizeof msg - 1) < 0) _exit(2);
    _exit(2);
  }
}

static void fatal(const char *what) {
  fprintf(stderr, "a64float-hw: fatal: %s: %s\n", what, strerror(errno));
  exit(4);
}

/* A complete hexadecimal token of 1 to 16 digits, no prefix. */
static int parse_hex(const char *t, uint64_t *v) {
  size_t n = strlen(t);
  if (n == 0 || n > 16) return 0;
  uint64_t x = 0;
  for (size_t i = 0; i < n; i++) {
    int c = (unsigned char)t[i], d;
    if (c >= '0' && c <= '9') d = c - '0';
    else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
    else if (c >= 'A' && c <= 'F') d = c - 'A' + 10;
    else return 0;
    x = (x << 4) | (uint64_t)d;
  }
  *v = x;
  return 1;
}

#define MAXTOK 8
static int tokenize(char *line, char **tok) {
  int n = 0;
  char *save = NULL;
  for (char *t = strtok_r(line, " \t\r\n", &save); t; t = strtok_r(NULL, " \t\r\n", &save)) {
    if (n == MAXTOK) return MAXTOK + 1;
    tok[n++] = t;
  }
  return n;
}

/* Parse tok[from .. n-1] as hex into v[]; 1 on success. */
static int parse_all(char **tok, int from, int n, uint64_t *v) {
  for (int i = from; i < n; i++)
    if (!parse_hex(tok[i], &v[i - from])) return 0;
  return 1;
}

static void reply(const char *fmt, const char *arg) {
  printf(fmt, arg);
  fflush(stdout);
}

int main(int argc, char **argv) {
  require_fp();
  hwcap2 = getauxval(AT_HWCAP2);
  have_fp16 = !!(hwcap & HWCAP_FPHP);
  have_bf16 = !!(hwcap2 & HWCAP2_BF16);
  have_afp = !!(hwcap2 & HWCAP2_AFP);
  have_frintts = !!(hwcap2 & HWCAP2_FRINT);
  run_cpu = pin_cpu();

  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_sigfpe;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGFPE, &sa, NULL) != 0) fatal("sigaction(SIGFPE)");
  sigset_t un;
  sigemptyset(&un);
  sigaddset(&un, SIGFPE);
  if (sigprocmask(SIG_UNBLOCK, &un, NULL) != 0) fatal("sigprocmask(SIG_UNBLOCK, SIGFPE)");
  trap_mask = probe_traps();
  traps_no_cause = probe_trap_cause();
  if (traps_no_cause) trap_mask = 0;
  startup_notices();

  if (argc > 1) {
    if (argc == 2 && strcmp(argv[1], "--selfcheck") == 0) return selfcheck() ? 0 : 1;
    fprintf(stderr, "usage: %s [--selfcheck]   (commands on stdin; see README.md)\n", argv[0]);
    return 2;
  }

  char line[512];
  char *tok[MAXTOK];
  while (fgets(line, sizeof line, stdin)) {
    if (!strchr(line, '\n') && !feof(stdin)) {
      /* overlong line: discard the rest, reject the command */
      int ch;
      while ((ch = getchar()) != EOF && ch != '\n') {}
      reply("E bad-args %s\n", "line-too-long");
      continue;
    }
    if (line[0] == '#') continue;
    int n = tokenize(line, tok);
    if (n == 0) continue;
    const char *op = tok[0];
    if (strcmp(op, "cpu") == 0 || strcmp(op, "traps") == 0 || strcmp(op, "ops") == 0 ||
        strcmp(op, "selfcheck") == 0) {
      if (n != 1) { reply("E bad-args %s\n", op); continue; }
      if (op[0] == 'c') print_cpu(stdout, "C ");
      else if (op[0] == 't') printf("T %x\n", trap_mask);
      else if (op[0] == 's') selfcheck();
      else {
        printf("O");
        for (size_t i = 0; i < NTABLE; i++)
          if (feat_ok(table[i].feat)) printf(" %s", table[i].name);
        printf("\n");
      }
      fflush(stdout);
      continue;
    }
    if (strcmp(op, "sweep") == 0 || strcmp(op, "sweep2") == 0) {
      /* sweep[2] <op> <fpcr> <start> <count> <pre> [<fpsr_in>] */
      int pair = op[5] == '2';
      uint64_t v[6] = { 0 };
      if (n < 6 || n > 7 || !parse_all(tok, 2, n, v)) { reply("E bad-args %s\n", op); continue; }
      const struct entry *se = lookup(tok[1]);
      if (!se) { reply("E unknown-op %s\n", tok[1]); continue; }
      uint64_t sfpcr = v[0], start = v[1], count = v[2], spre = v[3], sfpsr = n == 7 ? v[4] : 0;
      if (count && start + (count - 1) < start) { reply("E bad-args %s\n", op); continue; }
      struct outcome chk;
      memset(&chk, 0, sizeof chk);
      if (validate(se, sfpcr, sfpsr, &chk)) { print_outcome(se, &chk); continue; }
      printf("S %llx\n", (unsigned long long)count);
      fflush(stdout);
      sweep(se, sfpcr, start, count, spre, sfpsr, pair);
      fflush(stdout);
      continue;
    }
    const struct entry *e = lookup(op);
    if (!e) { reply("E unknown-op %s\n", op); continue; }
    /* <op> <fpcr> <a> <b> <c> [<fpsr_in> [<pre>]] */
    uint64_t v[6] = { 0, 0, 0, 0, 0, DEFAULT_PRE };
    if (n < 5 || n > 7 || !parse_all(tok, 1, n, v)) { reply("E bad-args %s\n", op); continue; }
    struct outcome o = execute(e, v[0], v[1], v[2], v[3], v[4], v[5]);
    print_outcome(e, &o);
  }
  return 0;
}
