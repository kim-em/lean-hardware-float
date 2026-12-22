#!/usr/bin/env bash
# x87 arithmetic, comparison and sequence differential tests
# (tests/ORACLES.md, x87 arithmetic and comparisons): the stubs of tests/hw/x87/arith.S against X86Float.X87
# (X86Float/X87/Spec/Arith.lean), every op under each rounding control (0x037F,
# 0x077F, 0x0B7F, 0x0F7F), on the edge corpus and on seeded random operands;
# glibc's fmal and sqrtl as black-box oracles (family `lib`,
# tests/ORACLES.md); and the full control word (below).
# Usage: x87-arith-tests.sh ci|nightly|vendor|observe|observe-scale
#   vendor: only the named C1 check (family `vendor`): fcomi, fcomip, fucomi
#   and fucomip with C1 preset to 1 must leave it unchanged, on every vendor
#   (the AMD EPYC 9R14 and the Intel Xeon 8488C leave it unchanged; the
#   SDM's FCOMI page says cleared).  It fails if the hardware clears it.
#   The CPU vendor cpuid gives is printed with the result.
#   observe: the hardware observations (tests/hw/x87/obs.c):
#   builds tests/.lake/hw/x87-obs with make (a C compiler only, no Lean) and writes
#   the raw reports pc.txt, pcb.txt, other.txt, unmasked.txt, c1.txt and cwseq.txt to one
#   directory, OUT (default tests/hw/x87/observations/<vendor>-<family>-<model>),
#   then, if python3 is present, the analysis (scripts/x87-observe-analyze.py)
#   to analysis.txt there.  Every report starts with the CPU line.
#   observe-scale: the observation report of fscale, fxtract, fprem and
#   fprem1 (docs/SPEC.md §31, *Sources, and what was observed*):
#   `x87scalediff --report` (SCALE_N random pairs per remainder op, default
#   50000; SEED, default 7) and the differential run `x87scalediff`
#   (SCALE_DIFF_N per op and control word, default 250000) to OUT/scale.txt,
#   OUT as for observe.  The report starts with the header of the driver's
#   `header` command (CPU, microcode, kernel, glibc, compiler) and the commit
#   it was built from.
# The exec part (x87execdiff, tests/hw/x87/exec.S): every op (fld and fstp m80fp included)
# with an exec function under each precision control (single, double,
# extended), each rounding control and each mask setting (all masked, each
# of the six unmasked, all unmasked, five pairs): 156 control words, a random
# preset status word per case, unmasked exceptions observed through SIGFPE.
# Input families: the arith and hw corpus (ci: each tuple once, spread over
# the control words; nightly: every tuple under every control word), and per
# op and control word EXEC_N cases of each of the families random (the arith
# and hw generators), pcb (results near overflow, tiny and beyond either end, for
# the seven instructions precision control affects), den (denormal and
# pseudo-denormal operands) and store (m32/m64 overflow and underflow, the
# integer limits): EXEC_N=250 in CI (about 1.1*10^7 checks, about 8 minutes
# of one core), 2500 nightly.  The scale part (x87scalediff, docs/SPEC.md
# §31): fscale, fxtract, fprem and fprem1, each with the condition codes
# preset to 1 and to 0, under the four rounding controls, on its corpus and
# SCALE_N random operand tuples per op and control word (250000 in CI,
# about 8*10^6 checks; 2500000 nightly).  PARTS selects the parts: arith
# (x87arithdiff), exec (x87execdiff), scale (x87scalediff); default all
# three.  JOBS (default 16): the most tasks each harness runs at once.
# Sample budget, as scripts/x87-hw-tests.sh: 10^7 random inputs per
# instruction op in CI (N per rounding control, four controls) and 3*10^7
# nightly; override with N=... (per control word).  The libm oracles get a
# fixed smaller count, LIB_N per control word: 25000 in CI (10^5 per
# function, with the corpus of 97336 fmal triples per control word) and
# 250000 nightly.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
parts=${PARTS:-arith,exec,scale}
case "$mode" in
  ci) n=${N:-2500000}; lib_n=${LIB_N:-25000}; exec_n=${EXEC_N:-250}; scale_n=${SCALE_N:-250000}; exec_corpus=share ;;
  nightly) n=${N:-7500000}; lib_n=${LIB_N:-250000}; exec_n=${EXEC_N:-2500}; scale_n=${SCALE_N:-2500000}; exec_corpus=all ;;
  vendor) n=${N:-100000}; lib_n=0 ;;
  observe)
    make -s -C tests/hw/x87 observe
    obs=tests/.lake/hw/x87-obs
    tag=$($obs cpu | sed -n 's/^# cpu vendor=\([^ ]*\) family=\([^ ]*\) model=\([^ ]*\).*/\1-\2-\3/p')
    out=${OUT:-tests/hw/x87/observations/$tag}
    mkdir -p "$out"
    for p in pc pcb other unmasked c1 cwseq; do
      nice -n 19 $obs $p > "$out/$p.txt"
      echo "wrote $out/$p.txt"
    done
    if command -v python3 >/dev/null && [ -f scripts/x87-observe-analyze.py ]; then
      nice -n 19 python3 scripts/x87-observe-analyze.py "$out" > "$out/analysis.txt"
      echo "wrote $out/analysis.txt"
    fi
    exit 0 ;;
  observe-scale)
    make -s -C tests/hw/x87
    lake -d tests build -q x87scalediff
    hw=tests/.lake/hw/x87-hw
    tag=$(echo header | $hw | sed -n 's/^# cpu vendor=\([^ ]*\) family=\([^ ]*\) model=\([^ ]*\).*/\1-\2-\3/p')
    out=${OUT:-tests/hw/x87/observations/$tag}
    mkdir -p "$out"
    rev=$(git rev-parse --short HEAD 2>/dev/null || echo unknown)
    git diff --quiet HEAD -- tests/hw/x87 tests/HardwareFloatTest X86Float 2>/dev/null || rev="$rev (with local changes)"
    { nice -n 19 tests/.lake/build/bin/x87scalediff --report --n "${SCALE_N:-50000}" --seed "${SEED:-7}" \
        | sed "6a # source tests/hw/x87/driver.c, arith.S and tests/HardwareFloatTest/X87ScaleDiff.lean at $rev"
      printf '#\n# Part 3, the differential run: x87scalediff --n %s --seed %s, every op (preset 1 and _p0)\n' \
        "${SCALE_DIFF_N:-250000}" "${SEED:-7}"
      echo "# under each rounding control on the corpus and the random tuples; failures=0: the model agrees."
      nice -n 19 tests/.lake/build/bin/x87scalediff --n "${SCALE_DIFF_N:-250000}" --seed "${SEED:-7}" --jobs "${JOBS:-16}" \
        | sed 's/ ms=[0-9]*//'; } > "$out/scale.txt"
    echo "wrote $out/scale.txt"
    exit 0 ;;
  *) echo "usage: $0 ci|nightly|vendor|observe|observe-scale"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
jobs=${JOBS:-16}
if [ "$mode" = vendor ]; then
  echo "seed=$seed n=$n (replay with SEED=$seed N=$n $0 $mode)"
else
  echo "seed=$seed n=$n lib_n=$lib_n exec_n=$exec_n scale_n=$scale_n parts=$parts (replay with SEED=$seed N=$n LIB_N=$lib_n EXEC_N=$exec_n SCALE_N=$scale_n PARTS=$parts $0 $mode)"
fi
make -s -C tests/hw/x87
lake -d tests build -q x87arithdiff x87execdiff x87scalediff
# The CPU vendor and model as cpuid gives them (the driver's `cpu` command).
echo cpu | tests/.lake/hw/x87-hw
if [ "$mode" = vendor ]; then
  st=0
  tests/.lake/build/bin/x87arithdiff --family vendor --n "$n" --seed "$seed" --jobs "$jobs" --quiet || st=$?
  exit $st
fi
st=0
if [[ ",$parts," == *,arith,* ]]; then
  tests/.lake/build/bin/x87arithdiff --family arith,sqrt,round,cmp,seq --n "$n" --seed "$seed" --jobs "$jobs" --quiet || st=$?
  tests/.lake/build/bin/x87arithdiff --family lib --n "$lib_n" --seed "$seed" --jobs "$jobs" --quiet || { r=$?; (( r > st )) && st=$r; }
fi
if [[ ",$parts," == *,exec,* ]]; then
  tests/.lake/build/bin/x87execdiff --corpus "$exec_corpus" --n "$exec_n" --seed "$seed" --jobs "$jobs" --quiet || { r=$?; (( r > st )) && st=$r; }
fi
if [[ ",$parts," == *,scale,* ]]; then
  tests/.lake/build/bin/x87scalediff --n "$scale_n" --seed "$seed" --jobs "$jobs" --quiet || { r=$?; (( r > st )) && st=$r; }
fi
exit $st
