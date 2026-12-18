#!/usr/bin/env bash
# Exhaustive binary32 unary sweeps against hardware (PLAN.md, Testing 4):
# all 2^32 inputs of sqrtss, cvtss2sd, cvttss2si (32 and 64 bits) and
# cvtsi2ss (32-bit source), in the default environment.
# Usage: sweep-tests.sh <shard> <nshards> [model]   (shard in 0..nshards-1)
# model: api (default: the compiled public API, F32.sqrtWith and F32.sqrt,
# ..., i.e. the fast implementations through the @[csimp] hooks), fast (the
# low-level X86Float.Fast functions), ref or spec.
set -euo pipefail
cd "$(dirname "$0")/.."
shard=${1:?shard}; nshards=${2:?nshards}; model=${3:-api}
total=$((1 << 32))
per=$(( (total + nshards - 1) / nshards ))
start=$(( shard * per ))
count=$(( per < total - start ? per : total - start ))
cores=$(nproc)
make -s -C tests/hw
status=0
for op in sqrtss cvtss2sd cvttss2si32 cvttss2si64 cvtsi2ss32; do
  t0=$(date +%s)
  tests/.lake/build/bin/sweep --op "$op" --model "$model" --start "$start" --count "$count" \
    --shards "$((cores * 2))" || status=1
  echo "  ($op shard $shard/$nshards took $(( $(date +%s) - t0 )) s)"
done
exit $status
