#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Exhaustive tests of A64 `bfcvt` (single to bfloat16) against the
# independent FPConvertBF oracle (tests/lean/X86FloatTest/A64BFOracle.lean),
# with `a64bfcvt spec` (PLAN.md, milestone 16; tests/ORACLES.md).  Any host.
#
# The sweeps (`list`):
#   * every one of the 2^32 binary32 operands in the four RMode settings
#     (FPCR 0, 400000, 800000, c00000), and with all five trap enables
#     (9f00: the trap outcomes); 5 sweeps of 2^32;
#   * every edge operand (the 2^25 with exponent field 0 or 255: zeros,
#     subnormals, infinities, NaNs, the only ones FZ and DN act on) in the
#     four RMode settings with FZ, DN and FZ+DN; with FZ16, AHP, and all
#     controls at once; and with trap enables (IOE, UFE, OFE, IXE, IDE,
#     UFE and IDE with FZ, all of them with FZ and DN); 24 sweeps of 2^25.
#
# Usage:
#   a64-bfcvt-tests.sh nightly <shard> <nshards> [model]
#       Shard <shard> (0-based) of every sweep: the <shard>-th of <nshards>
#       equal parts of each sweep's index range.
#   a64-bfcvt-tests.sh one <fpcr> <all|edge> [model]
#       One whole sweep.
#   a64-bfcvt-tests.sh list
# model: api (default: the compiled public API, through the @[csimp]
# hooks), api-env, ref or spec.
# Environment: CORES (default nproc): parallel tasks per sweep.
# Cost (tests/ORACLES.md): with the reference implementation behind the
# API, about 3.3 us per operand on one core (a 2^32 sweep about 4
# core-hours), and 8.7 us under FPCR = 0, where api also checks the
# default-environment API (about 10.4 core-hours); one night's set (5
# sweeps of 2^32, 24 of 2^25) is about 27 core-hours: 8 shards of about
# 50 minutes on a 4-core runner.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:?usage: a64-bfcvt-tests.sh nightly <shard> <nshards> [model] | one <fpcr> <all|edge> [model] | list}
cores=${CORES:-$(nproc)}
bin=.lake/build/bin/a64bfcvt

sweeps() {
  local rm c
  for rm in 0 400000 800000 c00000 9f00; do echo "$rm all"; done
  for rm in 0 400000 800000 c00000; do
    for c in 1000000 2000000 3000000; do printf '%x edge\n' $(( 0x$rm | 0x$c )); done
  done
  for c in 80000 4000000 7c80000 100 800 400 1000 8000 1000800 1008000 3009f00 c09f00; do
    echo "$c edge"
  done
}

status=0
run() {
  local out st=0 t0
  out=$(mktemp)
  t0=$(date +%s)
  "$bin" spec "$@" >"$out" 2>&1 || st=$?
  grep -E '^(TOTAL|MISMATCH|ERROR)' "$out" | head -20 || true
  if [[ $st -ne 0 ]]; then echo "FAIL (exit $st): $*"; status=1
  elif ! grep -q '^TOTAL' "$out"; then echo "FAIL (no TOTAL): $*"; status=1; fi
  echo "  ($* took $(( $(date +%s) - t0 )) s)"
  rm -f "$out"
}

case $mode in
  list) sweeps | nl -v0 -w1 -s' ' ;;
  one)
    fpcr=${2:?fpcr}; inputs=${3:?all|edge}; model=${4:-api}
    run --fpcr "$fpcr" --inputs "$inputs" --model "$model" --shards "$cores"
    ;;
  nightly)
    shard=${2:?shard}; nshards=${3:?nshards}; model=${4:-api}
    (( nshards >= 1 && shard >= 0 && shard < nshards )) || { echo "bad shard $shard of $nshards"; exit 2; }
    while read -r fpcr inputs; do
      if [[ $inputs == all ]]; then total=$((1 << 32)); else total=$((1 << 25)); fi
      per=$(( (total + nshards - 1) / nshards ))
      start=$(( shard * per ))
      count=$(( per < total - start ? per : total - start ))
      (( count > 0 )) || continue
      run --fpcr "$fpcr" --inputs "$inputs" --model "$model" --start "$start" --count "$count" --shards "$cores"
    done < <(sweeps)
    ;;
  *) echo "unknown mode $mode"; exit 2 ;;
esac
exit $status
