#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# A64 `bfcvt` on the hardware in the FPCR settings that matter (docs/SPEC.md §20).  Needs an AArch64 Linux host with FEAT_BF16 (e.g. Graviton3
# or Graviton4); run from the repository root after `lake -d tests build`, or let
# the script build.  About 18 minutes on a Graviton4 with 8 cores (steps
# 1-3 about 30 s, each 2^32 sweep about 4-5 minutes; see the time budget).
#
#   1. the driver checks and its known-answer self-check
#      (scripts/a64-hw-tests.sh selfcheck);
#   2. `a64hwdiff --ops bfcvt`: the reference implementation (`ref`) in
#      every non-trap FPCR setting (`--envs all`: default, rp rm rz, fz fz16
#      dn ahp and the combinations), the specification (`spec`) in the four
#      RMode settings, the known answers (`kat`), and the trap settings
#      (`ioe ufe ofe ixe ide fz-ufe fz-ide-ioe`, only those whose enables
#      stick in the driver's `traps` mask; the rest, all of them on
#      Graviton4, are logged as skipped);
#   3. `a64bfcvt hw --inputs edge` (the 2^25 operands with exponent field
#      0 or 255: zeros, subnormals, infinities and NaNs, the only operands
#      on which FZ and DN act) against the FPConvertBF oracle in the four
#      RMode settings with each of FZ, DN, FZ+DN, and with FZ16, AHP and
#      everything at once (which must change nothing), the library (`api`)
#      on every 64th operand: 15 sweeps;
#   4. `a64bfcvt hw` over all 2^32 operands against the oracle in RP, RM,
#      RZ and RN (RN is also `a64sweep --op bfcvt`), the
#      library on every 4096th operand.
#
# Usage: scripts/a64-bfcvt-hw.sh [all|quick]
#   all (default): everything above; quick: steps 1-3 only (a few minutes).
# Environment: CORES (default nproc) driver processes per sweep;
#   BUDGET (default 1680 s): the full sweeps of step 4 not started by then
#   are skipped and reported (exit 5: incomplete).
# Output: a log on stdout (redirect it to a file); each step prints its
# TOTAL lines and its time.  Exit status: 0 everything passed, 1 a mismatch,
# 2 not an AArch64 host or no FEAT_BF16, 3 an infrastructure error, 5 the
# time budget cut step 4 short.
set -uo pipefail
cd "$(dirname "$0")/.."
mode=${1:-all}
[[ $mode == all || $mode == quick ]] || { echo "usage: $0 [all|quick]"; exit 2; }
cores=${CORES:-$(nproc)}
budget=${BUDGET:-1680}
if [[ $(uname -m) != aarch64 ]]; then
  echo "a64-bfcvt-hw: needs an AArch64 Linux host (this is $(uname -m))" >&2; exit 2
fi
t_start=$(date +%s)
elapsed() { echo $(( $(date +%s) - t_start )); }
status=0
# fail <code>: record a failure; a mismatch (1) outranks an infrastructure
# error (3), which outranks an incomplete run (5)
fail() {
  case $1 in
    1) status=1 ;;
    3) [[ $status -ne 1 ]] && status=3 ;;
    *) [[ $status -eq 0 ]] && status=$1 ;;
  esac
  return 0
}

echo "== build"
make -s -C tests/hw/a64 || exit 3
lake -d tests build a64hwdiff a64bfcvt >/dev/null || exit 3
drv=tests/.lake/hw/a64float-hw
cpu=$(echo cpu | "$drv" 2>/dev/null)
echo "$cpu"
uname -a
if ! grep -q ' bf16=1 ' <<<"$cpu "; then
  echo "a64-bfcvt-hw: this CPU has no FEAT_BF16 (HWCAP2_BF16); bfcvt cannot run" >&2; exit 2
fi

echo "== 1. driver checks and self-check ($(elapsed) s)"
./scripts/a64-hw-tests.sh selfcheck || fail 1

# run <label> <cmd...>: run one harness command, print its summary lines
run() {
  local label=$1; shift
  local out st=0 t0
  out=$(mktemp); t0=$(date +%s)
  "$@" >"$out" 2>&1 || st=$?
  grep -E '^(TOTAL|MISMATCH|ERROR|FAIL|  )' "$out" | head -30
  echo "  [$label] exit $st, $(( $(date +%s) - t0 )) s: $*"
  case $st in 0) ;; 1) fail 1 ;; *) fail 3 ;; esac
  rm -f "$out"
}

echo "== 2. a64hwdiff on bfcvt ($(elapsed) s)"
run ref-envs tests/.lake/build/bin/a64hwdiff --model ref --ops bfcvt --envs all --n 200000 --jobs "$cores"
run spec-rmode tests/.lake/build/bin/a64hwdiff --model spec --ops bfcvt --envs default,rp,rm,rz --n 20000 --jobs "$cores"
run api-rmode tests/.lake/build/bin/a64hwdiff --model api --ops bfcvt --envs default,rp,rm,rz --n 50000 --jobs "$cores"
run kat tests/.lake/build/bin/a64hwdiff --model kat --ops bfcvt --no-corpus --n 0
# trap settings: only those whose enables stick on this CPU (the driver's
# `traps` mask; a64hwdiff fails a selection with nothing to compare, and
# Graviton4 keeps no trap enable), the rest logged as skipped
mask=$(echo traps | "$drv" 2>/dev/null | awk '$1 == "T" { print $2 }')
[[ -n "$mask" ]] || { echo "a64-bfcvt-hw: no reply to the driver traps query" >&2; fail 3; mask=0; }
trap_envs=()
for te in ioe:100 ufe:800 ofe:400 ixe:1000 ide:8000 fz-ufe:800 fz-ide-ioe:8100; do
  bits=$(( 0x${te#*:} ))
  if (( (0x$mask & bits) == bits )); then trap_envs+=("${te%%:*}")
  else echo "  [traps] skip ${te%%:*}: trap enables $(printf %x $bits) do not stick (mask $mask)"; fi
done
if (( ${#trap_envs[@]} > 0 )); then
  envs=$(IFS=,; echo "${trap_envs[*]}")
  run traps tests/.lake/build/bin/a64hwdiff --model ref --ops bfcvt --envs "$envs" --n 2000 --jobs "$cores"
else
  echo "  [traps] skip: no requested trap enable sticks on this CPU (mask $mask)"
fi

echo "== 3. edge operands (zeros, subnormals, infinities, NaNs) ($(elapsed) s)"
for rm in 0 400000 800000 c00000; do
  for c in 1000000 2000000 3000000; do
    run "edge $rm|$c" tests/.lake/build/bin/a64bfcvt hw --inputs edge --fpcr "$(printf %x $(( 0x$rm | 0x$c )))" \
      --shards "$cores" --lib-stride 64
  done
done
for f in 80000 4000000 7c80000 ; do
  run "edge $f" tests/.lake/build/bin/a64bfcvt hw --inputs edge --fpcr "$f" --shards "$cores" --lib-stride 64
done

if [[ $mode == all ]]; then
  echo "== 4. every operand, every rounding mode ($(elapsed) s)"
  for rm in 400000 800000 c00000 0; do
    if (( $(elapsed) > budget )); then
      echo "SKIPPED (time budget ${budget} s): a64bfcvt hw --fpcr $rm over all 2^32 operands"
      fail 5; continue
    fi
    run "all $rm" tests/.lake/build/bin/a64bfcvt hw --fpcr "$rm" --shards "$cores" --lib-stride 4096
  done
fi
echo "== done in $(elapsed) s, exit $status"
exit $status
