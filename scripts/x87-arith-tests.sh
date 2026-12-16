#!/usr/bin/env bash
# x87 arithmetic, comparison and sequence differential tests (PLAN.md,
# Testing 11; milestone 20c): the stubs of tests/hw/x87/arith.S against
# X86Float.X87 (X86Float/X87/Arith.lean), every op under each rounding
# control (0x037F, 0x077F, 0x0B7F, 0x0F7F), on the edge corpus and on
# seeded random operands; and glibc's fmal and sqrtl as black-box oracles
# (family `lib`, tests/ORACLES.md).  Usage: x87-arith-tests.sh ci|nightly|vendor
#   vendor: only the named C1 check (family `vendor`): fcomi, fcomip, fucomi
#   and fucomip with C1 preset to 1 must leave it unchanged, on every vendor
#   (decision 48: the AMD EPYC 9R14 and the Intel Xeon 8488C leave it
#   unchanged; the SDM's FCOMI page says cleared).  It fails if the hardware
#   clears it.  The CPU vendor cpuid gives is printed with the result.
# Sample budget, as scripts/x87-hw-tests.sh: 10^7 random inputs per
# instruction op in CI (N per rounding control, four controls) and 3*10^7
# nightly; override with N=... (per control word).  The libm oracles get a
# fixed smaller count, LIB_N per control word: 25000 in CI (10^5 per
# function, with the corpus of 97336 fmal triples per control word) and
# 250000 nightly.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
case "$mode" in
  ci) n=${N:-2500000}; lib_n=${LIB_N:-25000} ;;
  nightly) n=${N:-7500000}; lib_n=${LIB_N:-250000} ;;
  vendor) n=${N:-100000}; lib_n=0 ;;
  *) echo "usage: $0 ci|nightly|vendor"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
echo "seed=$seed n=$n lib_n=$lib_n (replay with SEED=$seed N=$n LIB_N=$lib_n $0 $mode)"
make -s -C tests/hw/x87
lake build -q x87arithdiff
# The CPU vendor and model as cpuid gives them (the driver's `cpu` command).
echo cpu | .lake/hw/x87-hw
if [ "$mode" = vendor ]; then
  st=0
  .lake/build/bin/x87arithdiff --family vendor --n "$n" --seed "$seed" --quiet || st=$?
  exit $st
fi
st=0
.lake/build/bin/x87arithdiff --family arith,sqrt,cmp,seq --n "$n" --seed "$seed" --quiet || st=$?
.lake/build/bin/x87arithdiff --family lib --n "$lib_n" --seed "$seed" --quiet || { r=$?; (( r > st )) && st=$r; }
exit $st
