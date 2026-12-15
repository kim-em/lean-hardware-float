#!/usr/bin/env bash
# The specification against Berkeley TestFloat (testfloat_gen, built by
# scripts/fetch-testfloat.sh).  Usage: testfloat-tests.sh ci|nightly
#  ci:      one full level-1 sweep of every function and rounding mode,
#           except that of each 3-operand mulAdd sweep (6133248 cases) a
#           seeded random sample of about 500000 cases is checked.
#  nightly: level 2 (much larger sweeps), about 2000000 sampled cases per
#           function and mode; mulAdd (level 2 has over 10^10 cases) gets
#           a complete level-1 sweep instead.
# Each mode runs the x86-64 forms (tininess after rounding), which include
# the x87 extF80 conversions (complete sweeps at both levels: they are
# small), then the A64 forms (`--arch a64`, tininess before rounding) for the specification and
# for the reference implementation (`--model ref`).
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
jobs=${JOBS:-$(nproc)}
seed=${SEED:-$(date +%s)}
echo "seed=$seed (replay with SEED=$seed $0 $mode)"
tf() { .lake/build/bin/testfloat --seed "$seed" --jobs "$jobs" --quiet "$@"; }
fma=f16_mulAdd,f32_mulAdd,f64_mulAdd
st=0
run() { local r=0; echo "== testfloat $*"; tf "$@" || r=$?; (( r > st )) && st=$r; return 0; }
case "$mode" in
  ci)
    for arch in "" "--arch a64" "--arch a64 --model ref"; do
      # shellcheck disable=SC2086
      run $arch --level 1 --sample 500000
    done ;;
  nightly)
    for arch in "" "--arch a64" "--arch a64 --model ref"; do
      # shellcheck disable=SC2086
      run $arch --level 2 --sample 2000000 --exclude "$fma"
      # shellcheck disable=SC2086
      run $arch --level 1 --funcs "$fma"
    done ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
exit $st
