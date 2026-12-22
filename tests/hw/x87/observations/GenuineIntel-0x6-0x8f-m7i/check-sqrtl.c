/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE. */

/* glibc sqrtl of the negative x87 denormal 8000:0000000000000001.
 * Output: the last line of check.txt.  Build: gcc -O0 check-sqrtl.c -lm. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fenv.h>
int main(void){ uint64_t m=1; uint16_t se=0x8000; long double x; memcpy(&x,&m,8); memcpy((char*)&x+8,&se,2);
 feclearexcept(FE_ALL_EXCEPT); volatile long double vx=x; volatile long double r=sqrtl(vx); uint16_t sw; __asm__ volatile("fnstsw %0":"=m"(sw));
 uint64_t rm; uint16_t rse; memcpy(&rm,(const void*)&r,8); memcpy(&rse,(const char*)&r+8,2);
 printf("glibc sqrtl -denorm80      %04x:%016llx sw=%04x\n",rse,(unsigned long long)rm,sw); return 0; }
