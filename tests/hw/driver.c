/* Hardware differential-testing driver for lean-x86-float.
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
 *                "F <dest> <mxcsr_at_fault>"
 *       where <dest> is the destination register (xmm0 low 64 bits, or rax
 *       for float->integer) as it was when the fault was taken.  The stub
 *       preloads the destination with a known value, so the caller can
 *       check whether it was written.
 *   cpu
 *       Output: "C <vendor> fma=<0|1> <model name>"
 *   ops
 *       Output: "O <op> <op> ..." listing every available op.
 *
 * Unknown ops produce "E unknown-op <op>".  The caller's MXCSR is always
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
  X(vfmadd132ss) X(vfmadd213ss) X(vfmadd231ss)                               \
  X(vfmadd132sd) X(vfmadd213sd) X(vfmadd231sd)                               \
  X(vfmsub213sd) X(vfnmadd213sd) X(vfmsub213ss) X(vfnmadd213ss)

#define DECL(n) extern uint64_t hw_##n(uint64_t, uint64_t, uint64_t, uint32_t, uint32_t *);
STUBS(DECL)

struct entry { const char *name; stub_t fn; int is_fma; int int_dest; };
#define ENT(n) { #n, hw_##n, strncmp(#n, "vf", 2) == 0, strncmp(#n, "cvtt", 4) == 0 },
static struct entry table[] = { STUBS(ENT) };
#define NTABLE (sizeof table / sizeof table[0])

static sigjmp_buf fault_env;
static volatile uint64_t fault_dest;
static volatile uint32_t fault_mxcsr;
static volatile int fault_int_dest;

static void on_sigfpe(int sig, siginfo_t *si, void *ctx) {
  (void)sig; (void)si;
  ucontext_t *uc = (ucontext_t *)ctx;
  fpregset_t fp = uc->uc_mcontext.fpregs;
  fault_mxcsr = fp->mxcsr;
  if (fault_int_dest) {
    fault_dest = (uint64_t)uc->uc_mcontext.gregs[REG_RAX];
  } else {
    uint64_t lo = fp->_xmm[0].element[0];
    uint64_t hi = fp->_xmm[0].element[1];
    fault_dest = lo | (hi << 32); /* element[] holds 32-bit words */
  }
  siglongjmp(fault_env, 1);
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
  printf("C %s fma=%d %s\n", vendor, have_fma(), m);
}

/* Execute one stub; kept out of line so that no caller locals live across
 * sigsetjmp. */
static __attribute__((noinline)) void run(const struct entry *e, uint64_t a,
                                          uint64_t b, uint64_t c, uint32_t in) {
  static uint32_t saved, out;
  static uint64_t r;
  __asm__ volatile("stmxcsr %0" : "=m"(saved));
  fault_int_dest = e->int_dest;
  if (sigsetjmp(fault_env, 1) == 0) {
    r = e->fn(a, b, c, in, &out);
    printf("R %llx %x\n", (unsigned long long)r, out);
  } else {
    __asm__ volatile("ldmxcsr %0" : : "m"(saved));
    printf("F %llx %x\n", (unsigned long long)fault_dest, fault_mxcsr);
  }
}

int main(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_sigfpe;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGFPE, &sa, NULL);
  int fma_ok = have_fma();

  char line[512];
  char op[64];
  while (fgets(line, sizeof line, stdin)) {
    if (line[0] == '\n' || line[0] == '#') continue;
    unsigned long long mx = 0, a = 0, b = 0, c = 0;
    int n = sscanf(line, "%63s %llx %llx %llx %llx", op, &mx, &a, &b, &c);
    if (n < 1) continue;
    if (strcmp(op, "cpu") == 0) { print_cpu(); fflush(stdout); continue; }
    if (strcmp(op, "ops") == 0) {
      printf("O");
      for (size_t i = 0; i < NTABLE; i++)
        if (!table[i].is_fma || fma_ok) printf(" %s", table[i].name);
      printf("\n"); fflush(stdout); continue;
    }
    struct entry *e = NULL;
    for (size_t i = 0; i < NTABLE; i++)
      if (strcmp(op, table[i].name) == 0) { e = &table[i]; break; }
    if (!e || (e->is_fma && !fma_ok) || n != 5) {
      printf("E %s %s\n", !e ? "unknown-op" : (n != 5 ? "bad-args" : "no-fma"), op);
      continue;
    }
    run(e, a, b, c, (uint32_t)mx & ~0x3Fu);
  }
  return 0;
}
