/* Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE. */

/* Hardware differential-testing driver for lean-hardware-float.
 *
 * Reads commands from stdin, one per line, and writes one result line per
 * command to stdout.  All numbers are hexadecimal without a 0x prefix.
 *
 *   <op> <mxcsr> <a> <b> <c>
 *       Execute the stub hw_<op> (see ops.S) with operands a, b, c, after
 *       loading MXCSR := mxcsr with the six sticky flag bits cleared.
 *       Output:  "R <result> <mxcsr_after>"
 *       If the instruction faults (an unmasked SIMD floating-point
 *       exception, delivered as SIGFPE), output:
 *                "F <reg> <dest> <mxcsr_at_fault>"
 *       where <reg> names the destination register and <dest> is its
 *       contents when the fault was taken:
 *         xmm0    low 64 bits of xmm0 (floating-point results),
 *         rax     rax (float->integer conversions),
 *         rflags  RFLAGS & 0x8D5, i.e. OF SF ZF AF PF CF (comis*, ucomis*).
 *       The stub preloads the destination with a known value (for RFLAGS,
 *       all six flags set), so the caller can check whether it was written.
 *       mxcsr must be a value this CPU accepts (no bits outside the
 *       MXCSR_MASK reported by fxsave, so in particular none above bit 15);
 *       otherwise the output is "E bad-mxcsr <op>" and nothing is executed.
 *   cpu
 *       Output: "C <vendor> fma=<0|1> sse41=<0|1> <model name>"
 *   ops
 *       Output: "O <op> <op> ..." listing every available op.
 *   sweep <op> <mxcsr> <start> <count> <b>
 *       Run the unary or integer-source <op> on every operand a in
 *       [start, start + count) (with prior destination b) and write, for each,
 *       a 16-byte little-endian binary record to stdout: the result (or the
 *       destination at a fault) as uint64, the MXCSR after (or at the fault)
 *       as uint32, and a uint32 status (0 = ok, 1 = fault).  Used for the
 *       exhaustive 2^32 sweeps; faults are only possible with unmasked
 *       exceptions.
 *
 * Unknown ops produce "E unknown-op <op>".  An op this CPU lacks the
 * feature for (FMA3 for vfmadd*, SSE4.1 for roundss/roundsd) is left out of
 * "ops", and a command or sweep naming it gets "E no-fma <op>" or
 * "E no-sse41 <op>" without running it.  The caller's MXCSR is always
 * restored after each command.
 */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ucontext.h>

typedef uint64_t (*stub_t)(uint64_t, uint64_t, uint64_t, uint32_t, uint32_t *);

#define STUBS(X)                                                              \
  X(addss) X(addsd) X(subss) X(subsd) X(mulss) X(mulsd) X(divss) X(divsd)    \
  X(minss) X(minsd) X(maxss) X(maxsd) X(andps) X(xorps) X(orps) X(andnps)    \
  X(sqrtss) X(sqrtsd) X(cvtss2sd) X(cvtsd2ss)                                \
  X(ucomiss) X(ucomisd) X(comiss) X(comisd)                                  \
  X(cvtsi2ss32) X(cvtsi2ss64) X(cvtsi2sd32) X(cvtsi2sd64)                    \
  X(cvttss2si32) X(cvttss2si64) X(cvttsd2si32) X(cvttsd2si64)                \
  X(roundss_00) X(roundss_01) X(roundss_02) X(roundss_03) X(roundss_04)     \
  X(roundss_05) X(roundss_06) X(roundss_07) X(roundss_08) X(roundss_09)     \
  X(roundss_0a) X(roundss_0b) X(roundss_0c) X(roundss_0d) X(roundss_0e)     \
  X(roundss_0f) X(roundss_14) X(roundss_37) X(roundss_f4) X(roundss_8b)     \
  X(roundsd_00) X(roundsd_01) X(roundsd_02) X(roundsd_03) X(roundsd_04)     \
  X(roundsd_05) X(roundsd_06) X(roundsd_07) X(roundsd_08) X(roundsd_09)     \
  X(roundsd_0a) X(roundsd_0b) X(roundsd_0c) X(roundsd_0d) X(roundsd_0e)     \
  X(roundsd_0f) X(roundsd_14) X(roundsd_37) X(roundsd_f4) X(roundsd_8b)     \
  X(cvtss2si32) X(cvtss2si64) X(cvtsd2si32) X(cvtsd2si64)                    \
  X(vfmadd132ss) X(vfmadd213ss) X(vfmadd231ss)                               \
  X(vfmadd132sd) X(vfmadd213sd) X(vfmadd231sd)                               \
  X(vfmsub213sd) X(vfnmadd213sd) X(vfmsub213ss) X(vfnmadd213ss)              \
  /* consumer sequences (seq.S), not single instructions */                 \
  X(seq_u64tosd) X(seq_u64toss) X(seq_u32tosd) X(seq_u32toss)               \
  X(seq_sd2u64) X(seq_ss2u64) X(seq_ss2si32viasd) X(seq_ss2si64viasd)       \
  X(seq_fabssd) X(seq_fnegsd) X(seq_fabsss) X(seq_fnegss)                   \
  X(seq_fminsd) X(seq_fmaxsd) X(seq_fminss) X(seq_fmaxss)

#define DECL(n) extern uint64_t hw_##n(uint64_t, uint64_t, uint64_t, uint32_t, uint32_t *);
STUBS(DECL)

enum dest { DEST_XMM0, DEST_RAX, DEST_RFLAGS };
static const char *const dest_name[] = { "xmm0", "rax", "rflags" };
#define DEST_OF(n)                                                            \
  (strncmp(n, "cvtt", 4) == 0 || strncmp(n, "cvtss2si", 8) == 0 ||            \
   strncmp(n, "cvtsd2si", 8) == 0 ? DEST_RAX                                  \
   : (strncmp(n, "comis", 5) == 0 || strncmp(n, "ucomis", 6) == 0)           \
       ? DEST_RFLAGS : DEST_XMM0)

/* The CPU feature an op needs beyond SSE2: FMA3 for vfmadd*, SSE4.1 for
 * roundss/roundsd. */
enum feat { F_SSE2, F_FMA, F_SSE41 };
#define FEAT_OF(n)                                                            \
  (strncmp(n, "vf", 2) == 0 ? F_FMA : strncmp(n, "round", 5) == 0 ? F_SSE41 : F_SSE2)

struct entry { const char *name; stub_t fn; enum feat feat; enum dest dest; };
#define ENT(n) { #n, hw_##n, FEAT_OF(#n), DEST_OF(#n) },
static struct entry table[] = { STUBS(ENT) };
#define NTABLE (sizeof table / sizeof table[0])

static sigjmp_buf fault_env;
static volatile uint64_t fault_dest;
static volatile uint32_t fault_mxcsr;
static volatile enum dest fault_dest_kind;

/* RFLAGS bits written by comis* and ucomis*: OF SF ZF AF PF CF. */
#define RFLAGS_MASK 0x8D5ull

static void on_sigfpe(int sig, siginfo_t *si, void *ctx) {
  (void)sig; (void)si;
  ucontext_t *uc = (ucontext_t *)ctx;
  fpregset_t fp = uc->uc_mcontext.fpregs;
  fault_mxcsr = fp->mxcsr;
  if (fault_dest_kind == DEST_RAX) {
    fault_dest = (uint64_t)uc->uc_mcontext.gregs[REG_RAX];
  } else if (fault_dest_kind == DEST_RFLAGS) {
    fault_dest = (uint64_t)uc->uc_mcontext.gregs[REG_EFL] & RFLAGS_MASK;
  } else {
    uint64_t lo = fp->_xmm[0].element[0];
    uint64_t hi = fp->_xmm[0].element[1];
    fault_dest = lo | (hi << 32); /* element[] holds 32-bit words */
  }
  siglongjmp(fault_env, 1);
}

/* The MXCSR bits this CPU accepts (MXCSR_MASK from the fxsave image; 0
 * there means the architectural default 0xFFBF). */
static uint32_t mxcsr_mask(void) {
  static uint8_t area[512] __attribute__((aligned(16)));
  memset(area, 0, sizeof area);
  __asm__ volatile("fxsave %0" : "=m"(area));
  uint32_t m;
  memcpy(&m, area + 28, 4);
  return m ? m : 0xFFBFu;
}

static int have_sse41(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  if (!__get_cpuid(1, &a, &b, &c, &d)) return 0;
  return !!(c & (1u << 19)); /* CPUID.01H:ECX.SSE4_1[bit 19] */
}

static int have_fma(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  if (!__get_cpuid(1, &a, &b, &c, &d)) return 0;
  /* FMA (bit 12) and OSXSAVE (bit 27); also require AVX state enabled. */
  if (!(c & (1u << 12)) || !(c & (1u << 27))) return 0;
  unsigned lo, hi;
  __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
  return (lo & 6) == 6;
}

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
  printf("C %s fma=%d sse41=%d %s\n", vendor, have_fma(), have_sse41(), m);
}

/* Execute one stub; kept out of line so that no caller locals live across
 * sigsetjmp. */
static __attribute__((noinline)) void run(const struct entry *e, uint64_t a,
                                          uint64_t b, uint64_t c, uint32_t in) {
  static uint32_t saved, out;
  static uint64_t r;
  __asm__ volatile("stmxcsr %0" : "=m"(saved));
  fault_dest_kind = e->dest;
  if (sigsetjmp(fault_env, 1) == 0) {
    r = e->fn(a, b, c, in, &out);
    printf("R %llx %x\n", (unsigned long long)r, out);
  } else {
    __asm__ volatile("ldmxcsr %0" : : "m"(saved));
    printf("F %s %llx %x\n", dest_name[e->dest], (unsigned long long)fault_dest,
           fault_mxcsr);
  }
}

/* Exhaustive sweep with binary output (see the header comment).  The fault
 * handler is armed once and re-armed only after a fault, so the common
 * (masked) case costs no system call per input. */
static unsigned char sweep_buf[16 * 4096];
static volatile size_t sweep_k;
static volatile uint64_t sweep_i;

static void sweep_emit(uint64_t r, uint32_t out, uint32_t status) {
  size_t k = sweep_k;
  memcpy(sweep_buf + k, &r, 8); memcpy(sweep_buf + k + 8, &out, 4);
  memcpy(sweep_buf + k + 12, &status, 4);
  k += 16;
  if (k == sizeof sweep_buf) { fwrite(sweep_buf, 1, k, stdout); k = 0; }
  sweep_k = k;
}

static __attribute__((noinline)) void sweep(const struct entry *e, uint32_t in, uint64_t start,
                                            uint64_t count, uint64_t b) {
  static uint32_t saved;
  __asm__ volatile("stmxcsr %0" : "=m"(saved));
  fault_dest_kind = e->dest;
  sweep_k = 0;
  sweep_i = 0;
  while (sweep_i < count) {
    if (sigsetjmp(fault_env, 1) != 0) {
      __asm__ volatile("ldmxcsr %0" : : "m"(saved));
      sweep_emit(fault_dest, fault_mxcsr, 1);
      sweep_i = sweep_i + 1;
      continue;
    }
    for (; sweep_i < count; sweep_i = sweep_i + 1) {
      uint32_t out;
      uint64_t r = e->fn(start + sweep_i, b, 0, in, &out);
      sweep_emit(r, out, 0);
    }
  }
  if (sweep_k) fwrite(sweep_buf, 1, sweep_k, stdout);
}

int main(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_sigfpe;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGFPE, &sa, NULL);
  int fma_ok = have_fma(), sse41_ok = have_sse41();
#define FEAT_OK(e) ((e)->feat == F_SSE2 || ((e)->feat == F_FMA ? fma_ok : sse41_ok))
#define FEAT_ERR(e) ((e)->feat == F_FMA ? "no-fma" : "no-sse41")
  uint32_t mx_ok = mxcsr_mask();

  char line[512];
  char op[64];
  while (fgets(line, sizeof line, stdin)) {
    if (line[0] == '\n' || line[0] == '#') continue;
    unsigned long long mx = 0, a = 0, b = 0, c = 0;
    int n = sscanf(line, "%63s %llx %llx %llx %llx", op, &mx, &a, &b, &c);
    if (n < 1) continue;
    if (strcmp(op, "cpu") == 0) { print_cpu(); fflush(stdout); continue; }
    if (strcmp(op, "sweep") == 0) {
      char sop[64];
      unsigned long long smx, start, count, sb;
      if (sscanf(line, "%*s %63s %llx %llx %llx %llx", sop, &smx, &start, &count, &sb) != 5) {
        printf("E bad-args sweep\n"); fflush(stdout); continue;
      }
      struct entry *se = NULL;
      for (size_t i = 0; i < NTABLE; i++)
        if (strcmp(sop, table[i].name) == 0) { se = &table[i]; break; }
      if (!se) { printf("E unknown-op %s\n", sop); fflush(stdout); continue; }
      if (!FEAT_OK(se)) { printf("E %s %s\n", FEAT_ERR(se), sop); fflush(stdout); continue; }
      if (smx & ~(unsigned long long)mx_ok) { printf("E bad-mxcsr %s\n", sop); fflush(stdout); continue; }
      sweep(se, (uint32_t)smx & ~0x3Fu, start, count, sb);
      fflush(stdout);
      continue;
    }
    if (strcmp(op, "ops") == 0) {
      printf("O");
      for (size_t i = 0; i < NTABLE; i++)
        if (FEAT_OK(&table[i])) printf(" %s", table[i].name);
      printf("\n"); fflush(stdout); continue;
    }
    struct entry *e = NULL;
    for (size_t i = 0; i < NTABLE; i++)
      if (strcmp(op, table[i].name) == 0) { e = &table[i]; break; }
    if (!e || !FEAT_OK(e) || n != 5) {
      printf("E %s %s\n", !e ? "unknown-op" : (n != 5 ? "bad-args" : FEAT_ERR(e)), op);
      continue;
    }
    if (mx & ~(unsigned long long)mx_ok) {
      printf("E bad-mxcsr %s\n", op);
      continue;
    }
    run(e, a, b, c, (uint32_t)mx & ~0x3Fu);
  }
  return 0;
}
