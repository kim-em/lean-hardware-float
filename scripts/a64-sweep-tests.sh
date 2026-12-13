#!/usr/bin/env bash
# Exhaustive A64 sweeps against the hardware (PLAN.md, milestone 13), with
# `a64sweep` and the driver tests/hw/a64 (AArch64 only).
#
# The sweeps (each one range of 2^32 indices, or 2^16 for the half unary
# ops; FPCR rounding modes rn 0, rp 400000, rm 800000, rz c00000):
#   * binary32 unary, FPCR = 0: fsqrt_s, fcvt_s2d, fcvt_s2h, fcvtzs_s2w,
#     fcvtzs_s2x, fcvtzu_s2w, fcvtzu_s2x, scvtf_w2s, ucvtf_w2s, and bfcvt
#     (binary32 to bfloat16, the A64-only bfloat16 operation): 10 sweeps;
#   * binary16 operand pairs in the four rounding modes: fadd, fsub, fmul,
#     fdiv, fnmul, fmin, fmax, fminnm, fmaxnm, fcmp, fcmpe (`--pairs`):
#     44 sweeps;
#   * binary16 unary (every input, in the four rounding modes, and with
#     FZ16, FZ and DN set): fsqrt, fneg, fabs, fcvt to single and double, the
#     20 float-to-integer conversions: small, run whole by every shard 0.
#
# Usage:
#   a64-sweep-tests.sh nightly <shard> <nshards> [<slice> <nslices>] [model]
#       Shard <shard> (0-based) of every 2^32 sweep (sweep index = <slice>
#       mod <nslices>, to spread the full coverage over several nights; the
#       default 0 1 runs all of them), and with shard 0 the half unary sweeps.
#   a64-sweep-tests.sh one <op> <fpcr> [pairs] [model]
#       One whole sweep.
#   a64-sweep-tests.sh list
#       The sweeps, one per line: <index> <op> <fpcr> <pairs|unary>.
# model: api (default: the compiled public API, i.e. the fast implementation
# through the @[csimp] hooks), ref or spec.
# Environment: CORES (default nproc): driver processes per sweep.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:?usage: a64-sweep-tests.sh nightly <shard> <nshards> [<slice> <nslices>] [model] | one <op> <fpcr> [pairs] [model] | list}
cores=${CORES:-$(nproc)}
bin=.lake/build/bin/a64sweep

sweeps() {
  local op m
  for op in fsqrt_s fcvt_s2d fcvt_s2h fcvtzs_s2w fcvtzs_s2x fcvtzu_s2w fcvtzu_s2x scvtf_w2s ucvtf_w2s bfcvt; do
    echo "$op 0 unary"
  done
  for m in 0 400000 800000 c00000; do
    for op in fadd fsub fmul fdiv fnmul fmin fmax fminnm fmaxnm fcmp fcmpe; do
      echo "${op}_h $m pairs"
    done
  done
}

half_unary_ops="fsqrt_h fneg_h fabs_h fcvt_h2s fcvt_h2d"
for k in zs zu ns nu as au ms mu ps pu; do half_unary_ops+=" fcvt${k}_h2w fcvt${k}_h2x"; done

status=0
# run <args...>: one a64sweep run; require its TOTAL line and exit 0.
run() {
  local out st=0 t0
  out=$(mktemp)
  t0=$(date +%s)
  "$bin" "$@" >"$out" 2>&1 || st=$?
  grep -E '^(TOTAL|MISMATCH|ERROR)' "$out" | head -20 || true
  if [[ $st -ne 0 ]]; then echo "FAIL (exit $st): $*"; tail -3 "$out"; status=1
  elif ! grep -q '^TOTAL' "$out"; then echo "FAIL (no TOTAL): $*"; status=1; fi
  echo "  ($* took $(( $(date +%s) - t0 )) s)"
  rm -f "$out"
}

case $mode in
  list)
    sweeps | nl -v0 -w1 -s' '
    ;;
  one)
    op=${2:?op}; fpcr=${3:?fpcr}; pairs=${4:-unary}; model=${5:-api}
    make -s -C tests/hw/a64
    if [[ $pairs == pairs ]]; then run --op "$op" --fpcr "$fpcr" --pairs --model "$model" --shards "$cores"
    else run --op "$op" --fpcr "$fpcr" --model "$model" --shards "$cores"; fi
    ;;
  nightly)
    shard=${2:?shard}; nshards=${3:?nshards}; slice=${4:-0}; nslices=${5:-1}; model=${6:-api}
    make -s -C tests/hw/a64
    total=$((1 << 32))
    per=$(( (total + nshards - 1) / nshards ))
    start=$(( shard * per ))
    count=$(( per < total - start ? per : total - start ))
    i=0
    while read -r op fpcr kind; do
      if (( i % nslices == slice )); then
        p=(); [[ $kind == pairs ]] && p=(--pairs)
        run --op "$op" --fpcr "$fpcr" "${p[@]}" --model "$model" --start "$start" --count "$count" --shards "$cores"
      fi
      i=$((i + 1))
    done < <(sweeps)
    if (( shard == 0 )); then
      for fpcr in 0 400000 800000 c00000 80000 1000000 2000000 1080000; do
        for op in $half_unary_ops; do run --op "$op" --fpcr "$fpcr" --model "$model" --shards 1; done
      done
    fi
    ;;
  *) echo "unknown mode $mode"; exit 2 ;;
esac
exit $status
