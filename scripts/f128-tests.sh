#!/usr/bin/env bash
# binary128 (milestone 21) against the oracle of tests/f128 (PLAN.md, Testing
# 11; tests/ORACLES.md): builds the oracle and `f128diff`, then runs every
# operation of the oracle in the four rounding modes on the edge corpus,
# the structured hard cases and seeded random operands, and prints the
# totals.
#
# Usage: f128-tests.sh [quick|full] [a64|x86]
#   quick (default): 200 random and 100 hard cases per operation;
#   full:            10^6 random and 10^4 hard cases per operation.
#   a64 | x86:       the target, which must match the oracle this machine
#                    builds (`long double` on AArch64, `__float128` on
#                    x86-64); default: the oracle's own.  On a64 every case
#                    also runs with FPCR.FZ and FPCR.DN set, which must
#                    change nothing.
#
# Environment: SEED (default 1), JOBS (default 4: model evaluation tasks),
# MODEL (default api; spec checks the specification directly),
# N and HARD (override the per-operation counts), NICE (default 19).
# Exit status: that of `f128diff` (0 pass, 1 mismatches, 2 usage,
# 3 infrastructure, 4 nothing checked, 77 a target this machine's oracle
# cannot check).
set -euo pipefail
cd "$(dirname "$0")/.."
level=${1:-quick}
target=${2:-}
seed=${SEED:-1}
jobs=${JOBS:-4}
model=${MODEL:-api}
case "$level" in
  quick) n=${N:-200}; hard=${HARD:-100} ;;
  full) n=${N:-1000000}; hard=${HARD:-10000} ;;
  *) echo "usage: $0 [quick|full] [a64|x86]"; exit 2 ;;
esac
case "$target" in
  ""|a64|x86) ;;
  *) echo "usage: $0 [quick|full] [a64|x86]"; exit 2 ;;
esac
make -s -C tests/f128
lake build f128diff
args=(--model "$model" --seed "$seed" --n "$n" --hard "$hard" --jobs "$jobs" --quiet)
[[ -n "$target" ]] && args+=(--target "$target")
echo "seed=$seed (replay with SEED=$seed $0 $level $target)"
st=0
nice -n "${NICE:-19}" .lake/build/bin/f128diff "${args[@]}" || st=$?
exit $st
