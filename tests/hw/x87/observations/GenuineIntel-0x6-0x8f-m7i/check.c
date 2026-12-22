/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE. */

/* A one-off check of x87 NaN ties, the denormal flag of fstp m32fp/m64fp,
 * and SSE and x87 square roots of a negative denormal.  Output: check.txt.
 * Build: gcc -O0 check.c -lm. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fenv.h>
#include <xmmintrin.h>
typedef struct { uint64_t m; uint16_t se; } __attribute__((packed)) x80;
static long double mk(uint16_t se, uint64_t m){ x80 v={m,se}; long double r; memcpy(&r,&v,10); return r; }
static void pr(const char*n, long double r, uint16_t sw){ x80 v; memcpy(&v,&r,10); printf("%-28s %04x:%016llx sw=%04x\n",n,v.se,(unsigned long long)v.m,sw); }
static uint16_t fsw(void){ uint16_t s; __asm__ volatile("fnstsw %0":"=m"(s)); return s; }
static void fclex(void){ __asm__ volatile("fnclex"); }
#define X87OP(name,ins,a,b) do{ long double x=a,y=b,r; fclex(); __asm__ volatile("fldt %1\n\tfldt %2\n\t" ins "\n\tfstpt %0":"=m"(r):"m"(y),"m"(x)); pr(name,r,fsw()); }while(0)
int main(void){
  unsigned a,b,c,d; char brand[49]={0};
  for(unsigned i=0;i<3;i++){ __asm__("cpuid":"=a"(a),"=b"(b),"=c"(c),"=d"(d):"a"(0x80000002+i)); memcpy(brand+16*i,&a,4);memcpy(brand+16*i+4,&b,4);memcpy(brand+16*i+8,&c,4);memcpy(brand+16*i+12,&d,4);}
  __asm__("cpuid":"=a"(a),"=b"(b),"=c"(c),"=d"(d):"a"(1)); printf("cpu: %s (cpuid1 eax=%08x)\n",brand,a);
  long double qn=mk(0xffff,0xc000000000000000ULL), qp=mk(0x7fff,0xc000000000000000ULL);
  long double sn=mk(0xffff,0x8000000000000001ULL), sp=mk(0x7fff,0x8000000000000001ULL);
  /* st(0)=x (first), st(1)=y; faddp etc compute st1 op st0 */
  X87OP("fadd  -qnan,+qnan","faddp",qn,qp); X87OP("fadd  +qnan,-qnan","faddp",qp,qn);
  X87OP("fmul  -qnan,+qnan","fmulp",qn,qp); X87OP("fmul  +qnan,-qnan","fmulp",qp,qn);
  X87OP("fadd  -snan,+snan","faddp",sn,sp); X87OP("fadd  +snan,-snan","faddp",sp,sn);
  /* store smallest x87 denormal to m64fp and m32fp */
  { long double x=mk(0x0000,1); double r64; float r32; uint16_t s;
    fclex(); __asm__ volatile("fldt %1\n\tfstpl %0":"=m"(r64):"m"(x)); s=fsw(); printf("%-28s %016llx sw=%04x\n","fstp m64 denorm80",*(unsigned long long*)&r64,s);
    fclex(); __asm__ volatile("fldt %1\n\tfstps %0":"=m"(r32):"m"(x)); s=fsw(); printf("%-28s %08x sw=%04x\n","fstp m32 denorm80",*(unsigned*)&r32,s); }
  /* sqrtss / sqrtsd of negative denormal */
  { uint32_t bi=0x80000001u; float f; memcpy(&f,&bi,4); unsigned m;
    _mm_setcsr(0x1f80); __m128 v=_mm_set_ss(f); v=_mm_sqrt_ss(v); m=_mm_getcsr(); float r=_mm_cvtss_f32(v); printf("%-28s %08x mxcsr=%04x\n","sqrtss 80000001",*(unsigned*)&r,m);
    uint64_t bd=0x8000000000000001ULL; double dd; memcpy(&dd,&bd,8); double rd;
    _mm_setcsr(0x1f80); __asm__ volatile("sqrtsd %1,%0":"=x"(rd):"x"(dd)); m=_mm_getcsr(); printf("%-28s %016llx mxcsr=%04x\n","sqrtsd 8000000000000001",*(unsigned long long*)&rd,m);
    feclearexcept(FE_ALL_EXCEPT); _mm_setcsr(0x1f80); volatile float vf=f; volatile float rf=sqrtf(vf); m=_mm_getcsr(); printf("%-28s %08x mxcsr=%04x\n","glibc sqrtf 80000001",*(unsigned*)&rf,m);
    long double x=mk(0x8000,1),rr; fclex(); __asm__ volatile("fldt %1\n\tfsqrt\n\tfstpt %0":"=m"(rr):"m"(x)); pr("fsqrt -denorm80",rr,fsw()); }
  return 0; }
