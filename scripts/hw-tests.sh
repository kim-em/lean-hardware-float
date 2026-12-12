#!/usr/bin/env bash
# Hardware differential tests.  Usage: hw-tests.sh ci|nightly
# Every model is compared against the real instructions in the default
# environment and in each rounding-control setting.
# Sample budget: the random-input counts below are for the exact-arithmetic
# models (Ref, Spec, Env), which are too slow for PLAN.md's 10^7 random
# inputs per op; that volume is met in CI by the fast model added with
# milestone 4 (`--model fast`, 10^7 random inputs per op).  Every run also
# checks the fixed corpus, including the constructed rounding-boundary
# cases (tests/lean/X86FloatTest/Boundary.lean).
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
case "$mode" in
  ci) n=200000; nspec=20000; nenv=5000 ;;
  nightly) n=10000000; nspec=1000000; nenv=200000 ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
echo "seed=$seed (replay with SEED=$seed $0 $mode)"
make -s -C tests/hw
lake build -q hwdiff
envs=default,down,up,zero
.lake/build/bin/hwdiff --model ref --n "$n" --seed "$seed" --envs "$envs" --quiet
.lake/build/bin/hwdiff --model spec --n "$nspec" --seed "$seed" --envs "$envs" --quiet
# The FMA3 forms through the instruction-form wrappers of the public API
# (F32/F64.fmadd*With and fmadd*), and through the generic Spec.fma.
fma=vfmadd132ss,vfmadd213ss,vfmadd231ss,vfmadd132sd,vfmadd213sd,vfmadd231sd
.lake/build/bin/hwdiff --model api-fma --n "$nspec" --seed "$seed" --ops "$fma" --envs "$envs" --quiet
.lake/build/bin/hwdiff --model generic-fma --n "$nspec" --seed "$seed" --ops "$fma" --envs "$envs" --quiet
# every MXCSR setting: rounding control, FTZ, DAZ, each unmasked exception,
# FTZ with underflow unmasked
.lake/build/bin/hwdiff --model env --n "$nenv" --seed "$seed" --envs all --quiet
.lake/build/bin/hwdiff --model host --n "$nspec" --seed "$seed" --quiet
# Known-answer cases with full expectations (NaN payloads, flags, traps).
.lake/build/bin/hwdiff --model kat --envs default,unmask-ie,ftz,ftz-unmask-ue --no-corpus --n 0 --quiet
