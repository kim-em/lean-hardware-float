#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Exhaustive A64 sweeps against the hardware (tests/ORACLES.md), with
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
#       Shard <shard> (0-based, < nshards) of every 2^32 sweep whose index
#       is <slice> mod <nslices> (0 <= slice < nslices; this spreads the full
#       coverage over several nights; the default 0 1 runs all of them), and
#       with shard 0 the half unary sweeps.  A selection that schedules no
#       sweep is an error.
#   a64-sweep-tests.sh one <op> <fpcr> [pairs] [model]
#       One whole sweep; the literal token `pairs` sweeps half operand pairs.
#   a64-sweep-tests.sh list
#       The sweeps, one per line: <index> <op> <fpcr> <pairs|unary>.
# model: api (default: the compiled public API, i.e. the fast implementation
# through the @[csimp] hooks), ref or spec.
# A sweep of an op the CPU lacks (bfcvt without FEAT_BF16; FEAT_FP16), as the
# driver advertises, exits 77 with a SKIP line: it is reported as skipped,
# not counted as coverage, and does not fail the run.  The driver's CPU
# identification (MIDR, HWCAPs) and notices are kept in the log.
# Environment: CORES (default nproc): driver processes per sweep;
# A64_DRIVER: use this driver instead of building tests/hw/a64 (the
# fixture tests, scripts/a64sweep-fixture-test.sh).
set -euo pipefail
cd "$(dirname "$0")/.."
usage="usage: a64-sweep-tests.sh nightly <shard> <nshards> [<slice> <nslices>] [model] | one <op> <fpcr> [pairs] [model] | list"
mode=${1:-}
[[ -n $mode ]] || { echo "$usage" >&2; exit 2; }
cores=${CORES:-$(nproc)}
bin=tests/.lake/build/bin/a64sweep
drv=()
if [[ -n ${A64_DRIVER:-} ]]; then drv=(--driver "$A64_DRIVER"); fi
die() { echo "a64-sweep-tests: $*" >&2; exit 2; }
build_driver() { if [[ -z ${A64_DRIVER:-} ]]; then make -s -C tests/hw/a64; fi; }
is_nat() { [[ $1 =~ ^[0-9]+$ ]] && (( ${#1} <= 10 )); }
check_model() { case $1 in api|ref|spec) ;; *) die "unknown model '$1' (api, ref or spec)" ;; esac; }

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

status=0 ran=0 skipped=0 failed=0
skips=()
# run <args...>: one a64sweep run; require its TOTAL line and exit 0, or a
# SKIP line and exit 77 (skipped: not coverage).  The driver's CPU lines
# (`CPU C ...`, and its stderr `a64float-hw: ...` identification and
# notices, once each) stay in the log.
run() {
  local out st=0 t0
  out=$(mktemp)
  t0=$(date +%s)
  "$bin" "$@" "${drv[@]}" >"$out" 2>&1 || st=$?
  grep -E '^(CPU|a64float-hw:)' "$out" | awk '!seen[$0]++' || true
  grep -E '^(SKIP|TOTAL|MISMATCH|ERROR)' "$out" | head -20 || true
  if [[ $st -eq 77 ]] && grep -q '^SKIP' "$out"; then
    echo "SKIPPED (not coverage): $*"; skipped=$((skipped + 1)); skips+=("$*")
  elif [[ $st -ne 0 ]]; then echo "FAIL (exit $st): $*"; tail -3 "$out"; status=1; failed=$((failed + 1))
  elif ! grep -q '^TOTAL' "$out"; then echo "FAIL (no TOTAL): $*"; status=1; failed=$((failed + 1))
  else ran=$((ran + 1)); fi
  echo "  ($* took $(( $(date +%s) - t0 )) s)"
  rm -f "$out"
}

summary() {
  echo "a64-sweep-tests: $ran sweeps passed, $failed failed, $skipped skipped (not coverage)"
  local k
  for k in "${skips[@]}"; do echo "  skipped: $k"; done
}

case $mode in
  list)
    [[ $# -eq 1 ]] || die "list takes no arguments"
    sweeps | nl -v0 -w1 -s' '
    ;;
  one)
    [[ $# -ge 3 && $# -le 5 ]] || { echo "$usage" >&2; exit 2; }
    op=$2; fpcr=$3; p=()
    if [[ ${4:-} == pairs ]]; then p=(--pairs); model=${5:-api}
    else [[ $# -le 4 ]] || die "one: the fourth argument must be 'pairs' when a fifth is given"; model=${4:-api}; fi
    check_model "$model"
    build_driver
    run --op "$op" --fpcr "$fpcr" "${p[@]}" --model "$model" --shards "$cores"
    summary
    ;;
  nightly)
    [[ $# -eq 3 || $# -eq 4 || $# -eq 5 || $# -eq 6 ]] || { echo "$usage" >&2; exit 2; }
    shard=$2; nshards=$3
    if [[ $# -eq 4 ]]; then slice=0; nslices=1; model=$4
    else slice=${4:-0}; nslices=${5:-1}; model=${6:-api}; fi
    for v in "$shard" "$nshards" "$slice" "$nslices"; do is_nat "$v" || die "nightly: '$v' is not a number"; done
    # decimal, also with leading zeros (bash arithmetic reads 010 as octal)
    shard=$((10#$shard)); nshards=$((10#$nshards)); slice=$((10#$slice)); nslices=$((10#$nslices))
    (( nshards >= 1 && nshards <= (1 << 32) )) || die "nightly: nshards must be in [1, 2^32], not $nshards"
    (( shard < nshards )) || die "nightly: shard $shard out of range [0, $nshards)"
    (( nslices >= 1 )) || die "nightly: nslices must be positive, not $nslices"
    (( slice < nslices )) || die "nightly: slice $slice out of range [0, $nslices)"
    check_model "$model"
    total=$((1 << 32))
    per=$(( (total + nshards - 1) / nshards ))
    start=$(( shard * per ))
    count=$(( per < total - start ? per : total - start ))
    sel=()
    if (( count > 0 )); then
      i=0
      while read -r op fpcr kind; do
        if (( i % nslices == slice )); then sel+=("$op $fpcr $kind"); fi
        i=$((i + 1))
      done < <(sweeps)
    fi
    if (( ${#sel[@]} == 0 && shard != 0 )); then
      die "nightly $shard $nshards $slice $nslices schedules no sweep"
    fi
    build_driver
    for x in "${sel[@]}"; do
      read -r op fpcr kind <<<"$x"
      p=(); [[ $kind == pairs ]] && p=(--pairs)
      run --op "$op" --fpcr "$fpcr" "${p[@]}" --model "$model" --start "$start" --count "$count" --shards "$cores"
    done
    if (( shard == 0 )); then
      for fpcr in 0 400000 800000 c00000 80000 1000000 2000000 1080000; do
        for op in $half_unary_ops; do run --op "$op" --fpcr "$fpcr" --model "$model" --shards 1; done
      done
    fi
    summary
    (( ran > 0 )) || { echo "a64-sweep-tests: no sweep ran"; status=1; }
    ;;
  *) echo "unknown mode $mode" >&2; echo "$usage" >&2; exit 2 ;;
esac
exit $status
