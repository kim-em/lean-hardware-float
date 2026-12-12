#!/usr/bin/env bash
# The specification against Berkeley TestFloat (testfloat_gen, built by
# scripts/fetch-testfloat.sh).  Usage: testfloat-tests.sh ci|nightly
#  ci:      one full level-1 sweep of every function and rounding mode,
#           except that of each 3-operand mulAdd sweep (6133248 cases) a
#           seeded random sample of about 500000 cases is checked.
#  nightly: level 2 (much larger sweeps), about 2000000 sampled cases per
#           function and mode; mulAdd (level 2 has over 10^10 cases) gets
#           a complete level-1 sweep instead.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
jobs=${JOBS:-$(nproc)}
seed=${SEED:-$(date +%s)}
echo "seed=$seed (replay with SEED=$seed $0 $mode)"
tf() { .lake/build/bin/testfloat --seed "$seed" --jobs "$jobs" --quiet "$@"; }
fma=f16_mulAdd,f32_mulAdd,f64_mulAdd
case "$mode" in
  ci) tf --level 1 --sample 500000 ;;
  nightly)
    r1=0; tf --level 2 --sample 2000000 --exclude "$fma" || r1=$?
    r2=0; tf --level 1 --funcs "$fma" || r2=$?
    exit $(( r1 > r2 ? r1 : r2 )) ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
