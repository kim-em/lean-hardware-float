#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The exactly specified C library functions against the host's C library
# (tests/ORACLES.md): builds the black-box oracle of tests/libm and
# `libmoracle`, then runs fmod, remainder, remquo, frexp, ldexp, scalbn,
# scalbln, ilogb, logb, nextafter, nexttoward and fdim at float, double and
# long double in the four rounding modes on the special operands and on
# seeded random ones, and prints the totals and the open choices observed.
#
# Usage: libm-exact-tests.sh [quick|full] [x86|a64]
#   quick (default): 2000 random operands (or pairs) per function and type;
#   full:            50000.
#   x86 (default) | a64: the target's C view (`X86Float.C`, `AArch64Float.C`),
#   which must match the host (`long double` is the x87 format on x86-64 and
#   binary128 on AArch64; a mismatch exits 77).
# Environment: SEED (default 1), N (overrides the count), NICE (default 19).
# Exit status: that of `libmoracle` (0 pass, 1 mismatches, 2 usage,
# 3 oracle errors, 77 the host is not the target).
set -euo pipefail
cd "$(dirname "$0")/.."
level=${1:-quick}
target=${2:-x86}
seed=${SEED:-1}
case "$level" in
  quick) n=${N:-2000} ;;
  full) n=${N:-50000} ;;
  *) echo "usage: $0 [quick|full] [x86|a64]"; exit 2 ;;
esac
case "$target" in
  x86|a64) ;;
  *) echo "usage: $0 [quick|full] [x86|a64]"; exit 2 ;;
esac
make -s -C tests/libm
lake -d tests build -q libmoracle
echo "seed=$seed (replay with SEED=$seed $0 $level $target)"
st=0
nice -n "${NICE:-19}" tests/.lake/build/bin/libmoracle --target "$target" --n "$n" --seed "$seed" || st=$?
exit $st
