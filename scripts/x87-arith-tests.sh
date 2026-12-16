#!/usr/bin/env bash
# x87 arithmetic, comparison and sequence differential tests (PLAN.md,
# Testing 11; milestone 20c): the stubs of tests/hw/x87/arith.S against
# X86Float.X87 (X86Float/X87/Arith.lean), every op under each rounding
# control (0x037F, 0x077F, 0x0B7F, 0x0F7F), on the edge corpus and on
# seeded random operands; and glibc's fmal and sqrtl as black-box oracles
# (family `lib`, tests/ORACLES.md); and the milestone 20d control-word
# settings (below).  Usage: x87-arith-tests.sh ci|nightly|vendor|observe
#   vendor: only the named vendor-difference check (family `vendor`: the
#   fcomi family leaves C1 unchanged on the AMD test machine, where the SDM
#   and the specification clear it; decision 42).  The CPU vendor is read
#   with cpuid by the driver: on AuthenticAMD the check expects C1
#   unchanged, on GenuineIntel cleared as the SDM specifies, and it fails if
#   the hardware differs; on any other vendor it is skipped (a SKIP line,
#   status 0).  The other modes run the ordinary checks on every vendor.
#   observe: the milestone 20d hardware observations (tests/hw/x87/obs.c):
#   builds .lake/hw/x87-obs with make (a C compiler only, no Lean) and writes
#   the raw reports pc.txt, pcb.txt, other.txt, unmasked.txt and c1.txt to one
#   directory, OUT (default tests/hw/x87/observations/<vendor>-<family>-<model>),
#   then, if python3 is present, the analysis (scripts/x87-observe-analyze.py)
#   to analysis.txt there.  Every report starts with the CPU line.
# Milestone 20d (the exec part, x87execdiff, tests/hw/x87/exec.S): every op
# with an exec function under each precision control (single, double,
# extended), each rounding control and each mask setting (all masked, each
# of the six unmasked, all unmasked, five pairs): 156 control words, a random
# preset status word per case, unmasked exceptions observed through SIGFPE.
# Input families: the 20c/20a corpus (ci: each tuple once, spread over the
# control words; nightly: every tuple under every control word), and per op
# and control word EXEC_N cases of each of the families random (the 20c and
# 20a generators), pcb (results near overflow, tiny and beyond either end, for
# the seven instructions precision control affects), den (denormal and
# pseudo-denormal operands) and store (m32/m64 overflow and underflow, the
# integer limits): EXEC_N=250 in CI (about 1.1*10^7 checks, about 8 minutes
# of one core), 2500 nightly.  PARTS selects the parts: arith (the 20c
# checks), exec (20d); default both.
# Sample budget, as scripts/x87-hw-tests.sh: 10^7 random inputs per
# instruction op in CI (N per rounding control, four controls) and 3*10^7
# nightly; override with N=... (per control word).  The libm oracles get a
# fixed smaller count, LIB_N per control word: 25000 in CI (10^5 per
# function, with the corpus of 97336 fmal triples per control word) and
# 250000 nightly.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
parts=${PARTS:-arith,exec}
case "$mode" in
  ci) n=${N:-2500000}; lib_n=${LIB_N:-25000}; exec_n=${EXEC_N:-250}; exec_corpus=share ;;
  nightly) n=${N:-7500000}; lib_n=${LIB_N:-250000}; exec_n=${EXEC_N:-2500}; exec_corpus=all ;;
  vendor) n=${N:-100000}; lib_n=0 ;;
  observe)
    make -s -C tests/hw/x87 observe
    obs=.lake/hw/x87-obs
    tag=$($obs cpu | sed -n 's/^# cpu vendor=\([^ ]*\) family=\([^ ]*\) model=\([^ ]*\).*/\1-\2-\3/p')
    out=${OUT:-tests/hw/x87/observations/$tag}
    mkdir -p "$out"
    for p in pc pcb other unmasked c1; do
      nice -n 19 $obs $p > "$out/$p.txt"
      echo "wrote $out/$p.txt"
    done
    if command -v python3 >/dev/null && [ -f scripts/x87-observe-analyze.py ]; then
      nice -n 19 python3 scripts/x87-observe-analyze.py "$out" > "$out/analysis.txt"
      echo "wrote $out/analysis.txt"
    fi
    exit 0 ;;
  *) echo "usage: $0 ci|nightly|vendor|observe"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
if [ "$mode" = vendor ]; then
  echo "seed=$seed n=$n (replay with SEED=$seed N=$n $0 $mode)"
else
  echo "seed=$seed n=$n lib_n=$lib_n exec_n=$exec_n parts=$parts (replay with SEED=$seed N=$n LIB_N=$lib_n EXEC_N=$exec_n PARTS=$parts $0 $mode)"
fi
make -s -C tests/hw/x87
lake build -q x87arithdiff x87execdiff
# The CPU vendor and model as cpuid gives them (the driver's `cpu` command).
echo cpu | .lake/hw/x87-hw
if [ "$mode" = vendor ]; then
  st=0
  .lake/build/bin/x87arithdiff --family vendor --n "$n" --seed "$seed" --quiet || st=$?
  # 77: neither AuthenticAMD nor GenuineIntel, the check was skipped
  (( st == 77 )) && st=0
  exit $st
fi
st=0
if [[ ",$parts," == *,arith,* ]]; then
  .lake/build/bin/x87arithdiff --family arith,sqrt,cmp,seq --n "$n" --seed "$seed" --quiet || st=$?
  .lake/build/bin/x87arithdiff --family lib --n "$lib_n" --seed "$seed" --quiet || { r=$?; (( r > st )) && st=$r; }
fi
if [[ ",$parts," == *,exec,* ]]; then
  .lake/build/bin/x87execdiff --corpus "$exec_corpus" --n "$exec_n" --seed "$seed" --quiet || { r=$?; (( r > st )) && st=$r; }
fi
exit $st
