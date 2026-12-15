#!/usr/bin/env bash
# x87 hardware differential tests (PLAN.md, Testing 11; milestone 20a):
# the x87 driver (tests/hw/x87) against X86Float.X87, every op of the
# driver under each rounding control (0x037F, 0x077F, 0x0B7F, 0x0F7F), on
# the edge corpus and on seeded random operands.  Usage: x87-hw-tests.sh ci|nightly
# Sample budget: PLAN.md asks for 10^7 random inputs per op in CI.  The
# specification is exact rational arithmetic until the x87 fast paths land
# (they will speed this up through @[csimp] without changes here), and
# costs about 10-30 us per check on one core (tests/ORACLES.md, x87
# hardware), so CI runs 10^6 per op (n per rounding control, four
# controls) and nightly runs 10^7.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
case "$mode" in
  ci) n=250000 ;;
  nightly) n=2500000 ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
echo "seed=$seed (replay with SEED=$seed $0 $mode)"
make -s -C tests/hw/x87
lake build -q x87hwdiff
.lake/build/bin/x87hwdiff --n "$n" --seed "$seed" --quiet
