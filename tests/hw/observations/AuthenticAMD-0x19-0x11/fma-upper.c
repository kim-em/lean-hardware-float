/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE. */

/* A one-off check of the destination bits above the scalar result of the
 * VEX-encoded FMA3 scalar forms (docs/SPEC.md §7, *Where the sources
 * disagree*).  Each form runs with distinct marker bits in every element
 * of the three sources; the whole 128-bit destination is printed.  The
 * SDM's Operation sections keep DEST[127:64] (sd) or DEST[127:32] (ss);
 * the APM's VFMADDnnnSD/SS pages say they are cleared.
 * Output: fma-upper.txt.  Build: gcc -O0 -mfma fma-upper.c */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <cpuid.h>
#include <gnu/libc-version.h>
#include <sys/utsname.h>

typedef struct { uint64_t q[2]; } x128;

#define FMA(ins, d, b, c, r) __asm__ volatile( \
  "vmovdqu %1,%%xmm0\n\tvmovdqu %2,%%xmm1\n\tvmovdqu %3,%%xmm2\n\t" \
  ins " %%xmm2,%%xmm1,%%xmm0\n\tvmovdqu %%xmm0,%0" \
  : "=m"(r) : "m"(d), "m"(b), "m"(c) : "xmm0", "xmm1", "xmm2")

static void pr(const char *n, x128 r) {
  printf("%-12s dest=%016llx_%016llx\n", n,
         (unsigned long long)r.q[1], (unsigned long long)r.q[0]);
}

int main(void) {
  unsigned a, b, c, d, fam, model, step;
  char brand[49] = {0}, vendor[13] = {0};
  __get_cpuid(0, &a, &b, &c, &d);
  memcpy(vendor, &b, 4); memcpy(vendor + 4, &d, 4); memcpy(vendor + 8, &c, 4);
  __get_cpuid(1, &a, &b, &c, &d);
  fam = (a >> 8) & 0xf; model = (a >> 4) & 0xf; step = a & 0xf;
  if (fam == 0xf) fam += (a >> 20) & 0xff;
  if (fam >= 6) model |= ((a >> 16) & 0xf) << 4;
  unsigned eax1 = a;
  for (unsigned i = 0; i < 3; i++)
    __get_cpuid(0x80000002 + i, (unsigned *)(brand + 16 * i), (unsigned *)(brand + 16 * i + 4),
                (unsigned *)(brand + 16 * i + 8), (unsigned *)(brand + 16 * i + 12));
  char mc[64] = "not found", line[256];
  FILE *f = fopen("/proc/cpuinfo", "r");
  while (f && fgets(line, sizeof line, f))
    if (strncmp(line, "microcode", 9) == 0) {
      char *p = strchr(line, ':'); if (p) { snprintf(mc, sizeof mc, "%s", p + 2); mc[strcspn(mc, "\n")] = 0; }
      break;
    }
  if (f) fclose(f);
  struct utsname u; uname(&u);
  printf("# cpu vendor=%s family=0x%x model=0x%x stepping=%u brand=%s cpuid1.eax=%08x\n",
         vendor, fam, model, step, brand, eax1);
  printf("# microcode %s\n", mc);
  printf("# kernel Linux %s\n", u.release);
  printf("# glibc %s, compiler gcc %s\n", gnu_get_libc_version(), __VERSION__);
  printf("# source fma-upper.c\n");
  printf("# dest: the 128-bit destination after the instruction, high quadword first.\n");
  printf("# Inputs: dest = 1.0 | 1111..., src2 = 2.0 | 2222..., src3 = 3.0 | 3333...\n");

  x128 dsd = {{0x3FF0000000000000ull, 0x1111111111111111ull}};
  x128 bsd = {{0x4000000000000000ull, 0x2222222222222222ull}};
  x128 csd = {{0x4008000000000000ull, 0x3333333333333333ull}};
  x128 dss = {{0x111111113F800000ull, 0x1111111111111111ull}};
  x128 bss = {{0x2222222240000000ull, 0x2222222222222222ull}};
  x128 css = {{0x3333333340400000ull, 0x3333333333333333ull}};
  x128 r;
  FMA("vfmadd132sd", dsd, bsd, csd, r); pr("vfmadd132sd", r);
  FMA("vfmadd213sd", dsd, bsd, csd, r); pr("vfmadd213sd", r);
  FMA("vfmadd231sd", dsd, bsd, csd, r); pr("vfmadd231sd", r);
  FMA("vfmadd132ss", dss, bss, css, r); pr("vfmadd132ss", r);
  FMA("vfmadd213ss", dss, bss, css, r); pr("vfmadd213ss", r);
  FMA("vfmadd231ss", dss, bss, css, r); pr("vfmadd231ss", r);
  return 0;
}
