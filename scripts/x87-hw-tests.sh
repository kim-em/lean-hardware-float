#!/usr/bin/env bash
# x87 hardware differential tests (tests/ORACLES.md, x87 hardware): the x87 driver
# (tests/hw/x87) against X86Float.X87, every op of the driver under each
# rounding control (0x037F, 0x077F, 0x0B7F, 0x0F7F), on the edge corpus and
# on seeded random operands.  Usage: x87-hw-tests.sh ci|nightly
# JOBS (default 16): the most (op, control word) tasks running at once.
# Sample budget: the target is 10^7 random inputs per op in CI.  The
# public x87 functions run the proved fast implementation through
# @[csimp], so CI runs 10^7 per op (n per rounding control, four controls)
# and nightly 3*10^7 (tests/ORACLES.md, x87 hardware).
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
case "$mode" in
  ci) n=2500000 ;;
  nightly) n=7500000 ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
jobs=${JOBS:-16}
echo "seed=$seed jobs=$jobs (replay with SEED=$seed $0 $mode)"
make -s -C tests/hw/x87
lake -d tests build -q x87hwdiff
tests/.lake/build/bin/x87hwdiff --n "$n" --seed "$seed" --jobs "$jobs" --quiet
# Self-test of the sweep stream check: stand-in drivers that run the real
# driver and then append one stray byte, or drop the last byte, must be
# reported as infrastructure errors (status 3), never as a pass.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
real="$PWD/tests/.lake/hw/x87-hw"
printf '#!/bin/sh\n"%s"\nprintf x\n' "$real" > "$tmp/extra-byte"
printf '#!/bin/sh\n"%s" | head -c -1\n' "$real" > "$tmp/short-read"
chmod +x "$tmp/extra-byte" "$tmp/short-read"
for stub in extra-byte short-read; do
  set +e
  tests/.lake/build/bin/x87hwdiff sweep --op fld32 --count 1 --shards 1 --driver "$tmp/$stub" > "$tmp/$stub.log" 2>&1
  status=$?
  set -e
  if [ "$status" != 3 ]; then
    echo "x87 sweep self-test: the $stub stand-in driver gave status $status, not 3"
    cat "$tmp/$stub.log"
    exit 1
  fi
  echo "x87 sweep self-test: $stub reported as an infrastructure error (status 3)"
done
