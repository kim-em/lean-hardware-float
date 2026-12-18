#!/usr/bin/env bash
# Cross-check the specification against the reference libraries (one oracle,
# two drivers; see tests/ORACLES.md).  Needs scripts/fetch-reflibs.sh and
# `lake -d tests build refcheck` first.  Runs the SSE forms, then the A64 forms
# (`--arch a64`: SoftFloat with tininess before rounding, FloatLib with the
# underflow flag not compared).  Usage: reflib-tests.sh ci|nightly
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
case "$mode" in
  ci) n_sf=5000; n_fl=2000 ;;
  nightly) n_sf=200000; n_fl=50000 ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
echo "seed=$seed (replay with SEED=$seed $0 $mode)"
st=0
echo "== softfloat-lean-code"
tests/.lake/build/bin/refcheck --oracle tests/reflibs/softfloat-oracle/.lake/build/bin/softfloat-oracle \
  --n "$n_sf" --seed "$seed" --quiet || st=1
echo "== FloatLib"
tests/.lake/build/bin/refcheck --oracle tests/reflibs/floatlib-oracle/run.sh \
  --n "$n_fl" --seed "$seed" --quiet || st=1
echo "== softfloat-lean-code, A64 forms (specification and reference implementation)"
tests/.lake/build/bin/refcheck --arch a64 --oracle tests/reflibs/softfloat-oracle/.lake/build/bin/softfloat-oracle \
  --n "$n_sf" --seed "$seed" --quiet || st=1
tests/.lake/build/bin/refcheck --arch a64 --model ref --oracle tests/reflibs/softfloat-oracle/.lake/build/bin/softfloat-oracle \
  --n "$n_sf" --seed "$seed" --quiet || st=1
echo "== FloatLib, A64 forms (UFC not compared)"
tests/.lake/build/bin/refcheck --arch a64 --oracle tests/reflibs/floatlib-oracle/run.sh \
  --n "$n_fl" --seed "$seed" --quiet || st=1
exit $st
