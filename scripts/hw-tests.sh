#!/usr/bin/env bash
# Hardware differential tests.  Usage: hw-tests.sh ci|nightly
# Every model is compared against the real instructions in the default
# environment and in each rounding-control setting.
# Sample budget: the target of 10^7 random inputs per op is met in CI by the
# fast model (`--model fast`, nfast per op and rounding-control setting,
# so 4*nfast = 10^7 per op); the exact-arithmetic models (Ref, Spec, Env)
# are too slow for that volume and run the smaller counts below.  Every run
# also checks the fixed corpus, including the constructed rounding-boundary
# cases (tests/HardwareFloatTest/Boundary.lean).
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-ci}
case "$mode" in
  ci) n=200000; nfast=2500000; nspec=20000; nenv=5000; nseq=5000; nnative=1000000 ;;
  nightly) n=7000000; nfast=17500000; nspec=700000; nenv=140000; nseq=140000; nnative=7000000 ;;
  *) echo "usage: $0 ci|nightly"; exit 2 ;;
esac
seed=${SEED:-$(date +%s)}
echo "seed=$seed (replay with SEED=$seed $0 $mode)"
make -s -C tests/hw
lake -d tests build -q hwdiff seqdiff
envs=default,down,up,zero
tests/.lake/build/bin/hwdiff --model ref --n "$n" --seed "$seed" --envs "$envs" --quiet
tests/.lake/build/bin/hwdiff --model fast --n "$nfast" --seed "$seed" --envs "$envs" --quiet
tests/.lake/build/bin/hwdiff --model spec --n "$nspec" --seed "$seed" --envs "$envs" --quiet
# The FMA3 forms through the instruction-form wrappers of the public API
# (F32/F64.fmadd*With and fmadd*), and through the generic Spec.fma.
fma=vfmadd132ss,vfmadd213ss,vfmadd231ss,vfmadd132sd,vfmadd213sd,vfmadd231sd
tests/.lake/build/bin/hwdiff --model api-fma --n "$nspec" --seed "$seed" --ops "$fma" --envs "$envs" --quiet
tests/.lake/build/bin/hwdiff --model generic-fma --n "$nspec" --seed "$seed" --ops "$fma" --envs "$envs" --quiet
# roundss/roundsd and cvtss2si/cvtsd2si through the public wrappers
# (F32.roundssWith, roundss, roundssEnv, cvt32With, cvt32, cvt32Env, ...)
rnd=$(printf 'roundss_%s,roundsd_%s,' 00 00 01 01 02 02 03 03 04 04 05 05 06 06 07 07 08 08 09 09 0a 0a 0b 0b 0c 0c 0d 0d 0e 0e 0f 0f 14 14 37 37 f4 f4 8b 8b)cvtss2si32,cvtss2si64,cvtsd2si32,cvtsd2si64
tests/.lake/build/bin/hwdiff --model api-round --n "$nspec" --seed "$seed" --ops "$rnd" --envs "$envs" --quiet
# the 15 MXCSR settings of HwDiff.envTable: each rounding control, FTZ,
# DAZ, FTZ with DAZ, each exception unmasked, all unmasked, FTZ with
# underflow unmasked
tests/.lake/build/bin/hwdiff --model env --n "$nenv" --seed "$seed" --envs all --quiet
# the same through the public API (F64.addEnv, ...: the fast environment operations)
tests/.lake/build/bin/hwdiff --model apienv --n "$nspec" --seed "$seed" --envs all --quiet
tests/.lake/build/bin/hwdiff --model host --n "$nspec" --seed "$seed" --quiet
# the native path: the default-rounding API, compiled to core's
# Float/Float32 with the integer fallback for NaN results, whole result bits
tests/.lake/build/bin/hwdiff --model native --n "$nnative" --seed "$seed" --quiet
# the consumer sequences (X86Float/Consumer, tests/hw/seq.S)
tests/.lake/build/bin/seqdiff --n "$nseq" --seed "$seed" --quiet
# Known-answer cases with full expectations (NaN payloads, flags, traps).
tests/.lake/build/bin/hwdiff --model kat --envs default,unmask-ie,ftz,ftz-unmask-ue --no-corpus --n 0 --quiet
# the exactly specified C library functions against the host's C library
# (tests/libm, a black-box oracle)
scripts/libm-exact-tests.sh quick x86
