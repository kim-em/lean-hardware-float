#!/usr/bin/env bash
# Hardware differential tests.  Usage: hw-tests.sh ci|nightly
# Every model is compared against the real instructions in the default
# environment and in each rounding-control setting.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
case "$mode" in
  ci) n=200000; nspec=20000; nenv=5000 ;;
  nightly) n=10000000; nspec=1000000; nenv=200000 ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
echo "seed=$seed (replay with SEED=$seed $0 $mode)"
make -s -C tests/hw
lake build -q hwdiff
envs=default,down,up,zero
.lake/build/bin/hwdiff --model ref --n "$n" --seed "$seed" --envs "$envs" --quiet
.lake/build/bin/hwdiff --model spec --n "$nspec" --seed "$seed" --envs "$envs" --quiet
# every MXCSR setting: rounding control, FTZ, DAZ, each unmasked exception
.lake/build/bin/hwdiff --model env --n "$nenv" --seed "$seed" --envs all --quiet
.lake/build/bin/hwdiff --model host --n "$nspec" --seed "$seed" --quiet
# Known-answer cases with full expectations (NaN payloads, flags, traps).
.lake/build/bin/hwdiff --model kat --envs default,unmask-ie --no-corpus --n 0 --quiet
