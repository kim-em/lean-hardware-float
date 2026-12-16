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
# for the reference implementation (`--model ref`), then the binary128
# functions (`--arch f128 --model api`, milestone 21: the f128_* vectors with
# tininess before rounding, against the public AArch64Float.F128 API) on a
# seeded sample of F128_SAMPLE cases per function and mode (default 20000 in
# ci, 200000 nightly).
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
    done
    run --arch f128 --model api --level 1 --sample "${F128_SAMPLE:-20000}" ;;
  nightly)
    for arch in "" "--arch a64" "--arch a64 --model ref"; do
      # shellcheck disable=SC2086
      run $arch --level 2 --sample 2000000 --exclude "$fma"
      # shellcheck disable=SC2086
      run $arch --level 1 --funcs "$fma"
    done
    run --arch f128 --model api --level 1 --sample "${F128_SAMPLE:-200000}" ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
exit $st
