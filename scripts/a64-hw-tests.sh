#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# AArch64 hardware tests.  Builds the A64 driver (tests/hw/a64), checks that
# the stubs are exactly the expected ops and each holds the instruction its
# name says, checks the driver's protocol handling, prints the CPU
# (MIDR_EL1, HWCAPs, trap support) and runs the driver's built-in
# known-answer self-check, derived by hand from the Arm ARM.  Exits nonzero
# on any failure.  Must run on an AArch64 Linux machine.
#
# Usage: a64-hw-tests.sh [selfcheck|ci|nightly]
#   selfcheck (default): the checks above only;
#   ci, nightly: then the hardware differential tests through the Lean
#   harness (`lake -d tests exe a64hwdiff`, tests/HardwareFloatTest/A64HwDiff.lean):
#   the reference implementation (model `ref`) in FPCR = 0 and the three
#   directed rounding modes, the compiled public API (`api`, which runs the
#   reference implementation through @[csimp]), the specification (`spec`),
#   Lean's host Float/Float32 (`host`, FPCR = 0, non-NaN results), the
#   native path (`native`, FPCR = 0: the default-environment binary32 and
#   binary64 arithmetic compiled to core's Float/Float32, whole result), the
#   known answers and bit examples (`kat`), `ref` under the 64 FPCR control
#   settings that need no trap support (`--envs all`: each RMode with each
#   combination of FZ, FZ16, DN and AHP), `api` and `spec` there on random
#   inputs, and, where some trap enable sticks, `ref` on the trap grid
#   (`--envs traps`: every combination of the sticking enables with FZ,
#   FZ16, DN, AHP and RN/RZ, random inputs only); it is skipped, with a
#   SKIP line, where none sticks (Graviton4).  Every run
#   but the `--no-corpus` ones also checks the corpus
#   (tests/HardwareFloatTest/A64Gen.lean), and a quarter of the random
#   commands start from a random nonzero FPSR.
#   Sample budget per op and setting: ci n=10^7 for ref in FPCR = 0 (the
#   target of 10^7 random inputs per op in CI), 2*10^5 in each directed rounding
#   mode, 2000 in each of the 64 settings (api and spec 500 there, ref 20
#   in each trap-grid setting; native 10^6 in FPCR = 0).  nightly is sharded: SHARD=k
#   SHARDS=K runs shard k (0-based) of K, with seed SEED+k and 1/K of the
#   nightly totals per op: ref 6*10^7 in FPCR = 0 and 6*10^6 in each
#   directed mode, api 6*10^5 and spec 1.2*10^6 in the four RMode settings,
#   host and native 6*10^6, ref 2*10^5 in each of the 64 settings, api and spec
#   3*10^4 there, ref 3000 in each trap-grid setting; the known answers run in
#   shard 0.  Sizing (measured on Graviton4, tests/ORACLES.md): with K = 6
#   a shard is about 2 hours on 4 cores, well inside the 6-hour job limit.
set -euo pipefail
mode=${1:-selfcheck}
case "$mode" in
  selfcheck) ;;
  ci) n=10000000; ndir=200000; nspec=20000; napi=50000; nhost=200000; nenv=2000
      ngrid=500; ntrap=20; nnative=1000000 ;;
  nightly)
    shards=${SHARDS:-1}; shard=${SHARD:-0}
    (( shards >= 1 && shard >= 0 && shard < shards )) || { echo "bad SHARD=$shard SHARDS=$shards"; exit 2; }
    per() { echo $(( ($1 + shards - 1) / shards )); }
    n=$(per 60000000); ndir=$(per 6000000); napi=$(per 600000); nspec=$(per 1200000)
    nhost=$(per 6000000); nenv=$(per 200000); ngrid=$(per 30000); ntrap=$(per 3000)
    nnative=$(per 6000000) ;;
  *) echo "usage: $0 [selfcheck|ci|nightly]"; exit 2 ;;
esac
cd "$(dirname "$0")/.."
if [[ $(uname -m) != aarch64 ]]; then
  echo "a64-hw-tests: needs an AArch64 Linux host (this is $(uname -m))" >&2
  exit 2
fi
make -s -C tests/hw/a64
drv=tests/.lake/hw/a64float-hw

# Protocol: one flushed reply per command on a persistent pipe.
coproc DRV { "$drv" 2>/dev/null; }
ask() {
  local reply
  echo "$1" >&"${DRV[1]}"
  if ! read -r -t 10 reply <&"${DRV[0]}"; then
    echo "a64-hw-tests: no reply to '$1' within 10 s (unflushed?)" >&2; exit 1
  fi
  if [[ $reply != "$2" ]]; then
    echo "a64-hw-tests: '$1' gave '$reply', expected '$2'" >&2; exit 1
  fi
}
ask "fadd_s 0 3f800000 40000000 0" "R 40400000 0"
ask "fsqrt_s 0 bf800000 0 0 bogus" "E bad-args fsqrt_s"
ask "fadd_s 0 3f800000 40000000 0 10typo" "E bad-args fadd_s"
ask "fadd_s 0 3f800000 40000000 0 0 0 0" "E bad-args fadd_s"
ask "fadd_s 0 3f800000 40000000" "E bad-args fadd_s"
ask "fadd_s 0 0x1 0 0" "E bad-args fadd_s"
ask "fadd_s 0 10000000000000000 0 0" "E bad-args fadd_s"
ask "nosuch 0 0 0 0" "E unknown-op nosuch"
ask "fadd_s 2 0 0 0" "E bad-fpcr fadd_s"
ask "fadd_s 0 0 0 0 100" "E bad-fpsr fadd_s"
ask "cpu extra" "E bad-args cpu"
ask "sweep fsqrt_s 0 0 0 0" "S 0"
ask "sweep fsqrt_s 0 0 1x 0" "E bad-args sweep"
ask "fadd_s 0 3f800000 3f800000 0 9f" "R 40000000 9f"
exec {DRV[1]}>&-
wait "$DRV_PID"
echo "a64-hw-tests: protocol checks passed"

echo cpu | "$drv"
echo traps | "$drv"
"$drv" --selfcheck
[[ $mode == selfcheck ]] && exit 0

seed=${SEED:-$(date +%s)}
if [[ $mode == nightly ]]; then
  echo "seed=$seed shard=$shard of $shards (replay with SEED=$seed SHARD=$shard SHARDS=$shards $0 $mode)"
  seed=$(( seed + shard ))
else
  echo "seed=$seed (replay with SEED=$seed $0 $mode)"
fi
lake -d tests build -q a64hwdiff
hw=tests/.lake/build/bin/a64hwdiff
st=0
run() { echo "== a64hwdiff $*"; "$hw" --seed "$seed" --quiet "$@" || st=1; }
run --model ref --n "$n" --envs default
run --model ref --n "$ndir" --envs rp,rm,rz
run --model api --n "$napi" --envs default,rp,rm,rz
run --model spec --n "$nspec" --envs default,rp,rm,rz
run --model host --n "$nhost"
run --model native --n "$nnative"
[[ $mode == nightly && $shard != 0 ]] || run --model kat --no-corpus --n 0
run --model ref --n "$nenv" --envs all
run --model api --no-corpus --n "$ngrid" --envs all
run --model spec --no-corpus --n "$ngrid" --envs all
# the exactly specified C library functions against the host's C library
# (tests/libm, a black-box oracle; binary128 `long double`)
scripts/libm-exact-tests.sh quick a64 || st=1
# the trap grid (every combination of the sticking enables with FZ, FZ16,
# DN, AHP and RN/RZ), only where some trap enable sticks: on a machine
# without trapping every command would be `U traps` and nothing checked
tmask=$(echo traps | "$drv" | awk '{print $2}')
if [[ -z $tmask || $(( 16#$tmask )) -eq 0 ]]; then
  echo "SKIP a64hwdiff --envs traps: no FPCR trap enable sticks on this CPU (traps=${tmask:-?})"
else
  run --model ref --no-corpus --n "$ntrap" --envs traps
fi
exit $st
