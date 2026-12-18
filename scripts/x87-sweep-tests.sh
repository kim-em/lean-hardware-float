#!/usr/bin/env bash
# Exhaustive x87 sweeps against hardware (tests/ORACLES.md, x87 hardware): fld m32fp on
# all 2^32 binary32 inputs and fild m32int on all 2^32 integers, against
# X86Float.X87 (result bits, flags, C1), under the default control word.
# Usage: x87-sweep-tests.sh <shard> <nshards>   (shard in 0..nshards-1)
# Cost: about 10.7 us per input on one core of an AMD EPYC 9R14 with the
# specification (tests/ORACLES.md, x87 exhaustive sweeps), so the two
# sweeps are about 26 core-hours; a shard of 16 is about 1.6 core-hours
# (shard 0 of 16 took 5764 core-seconds there).
set -euo pipefail
cd "$(dirname "$0")/.."
shard=${1:?shard}; nshards=${2:?nshards}
total=$((1 << 32))
per=$(( (total + nshards - 1) / nshards ))
start=$(( shard * per ))
count=$(( per < total - start ? per : total - start ))
cores=$(nproc)
make -s -C tests/hw/x87
lake -d tests build -q x87hwdiff
status=0
for op in fld32 fild32; do
  t0=$(date +%s)
  tests/.lake/build/bin/x87hwdiff sweep --op "$op" --cw 37f --start "$start" --count "$count" \
    --shards "$((cores * 2))" || status=1
  echo "  ($op shard $shard/$nshards took $(( $(date +%s) - t0 )) s on $cores cores)"
done
exit $status
