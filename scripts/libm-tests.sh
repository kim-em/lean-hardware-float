#!/usr/bin/env bash
# The C library's rounding functions as a black box (tests/ORACLES.md, C
# library rounding functions): rint, nearbyint, trunc, floor, ceil, round,
# roundeven, lrint and llrint at float, double and long double, under each
# rounding direction, against the C contract and this library's C view of
# the host.  Usage: libm-tests.sh ci|nightly
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
case "$mode" in
  ci) n=20000 ;;
  nightly) n=500000 ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
echo "seed=$seed (replay with SEED=$seed $0 $mode)"
make -s -C tests/libm
lake -d tests build -q libmround
tests/.lake/build/bin/libmround --n "$n" --seed "$seed"
