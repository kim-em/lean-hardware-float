#!/usr/bin/env bash
# Hardware differential tests.  Usage: hw-tests.sh ci|nightly
# Every model in the library is compared against the real instructions.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
case "$mode" in
  ci) n=20000 ;;
  nightly) n=1000000 ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
echo "seed=$seed (replay with SEED=$seed $0 $mode)"
make -s -C tests/hw
.lake/build/bin/hwdiff --model host --n "$n" --seed "$seed" --quiet
# Known-answer cases with full expectations (NaN payloads, flags, traps).
.lake/build/bin/hwdiff --model kat --envs default,unmask-ie --no-corpus --n 0 --quiet
