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
