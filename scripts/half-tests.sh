#!/usr/bin/env bash
# binary16 and bfloat16 against the oracle of tests/half (PLAN.md, Testing 4;
# tests/ORACLES.md).  Two comparisons:
#   * the C oracle's integer-arithmetic part ("A") against its
#     hardware-instruction part ("B": F16C, SSE, AVX512-BF16), in C
#     (`half-oracle selfcheck`);
#   * `Ref` (proved equal to `Spec`) against A, in Lean (`halftest`).
#
# Usage:
#   half-tests.sh ci
#       All unary inputs, special-value pairs and seeded random pairs in all
#       six modes; sampled A-vs-B self-check.  A few minutes on 4 cores.
#   half-tests.sh nightly <shard> <nshards> [<slice> <nslices>]
#       Shard <shard> (0-based) of every exhaustive sweep, for both formats:
#       all 2^32 operand pairs of add, sub, mul, div and all 2^32 binary32
#       inputs of the narrowing from binary32, in all six rounding modes
#       (60 sweeps), and all 2^32 operand pairs of min, max, ucomi, comi,
#       eq, lt, le, unordered (16 sweeps; they ignore the rounding mode):
#       76 sweeps of 2^32, Ref against A, and A against B where B exists
#       (the four SSE modes; binary16 only with F16C); plus the CI suite
#       with a larger sample and a shard-dependent seed.  With <nslices> > 1
#       only the sweeps with index = <slice> mod <nslices> are run, to spread
#       the full coverage over several nights.
#   half-tests.sh sweep <fmt> <op> <rm>
#       One whole sweep on this machine (A against B where B exists, then Ref
#       against A).
#
# Every child run must exit 0 and print its summary (`TOTAL` line); the
# only runs left out are the explicit skips: the binary16 hardware
# self-check without F16C (A is still compared with Ref), and the
# self-check in rna and rod, which have no hardware counterpart.
#
# Environment: SEED (default 1), CORES (default nproc), HALF_ORACLE_NO_F16C=1
# (pretend the CPU has no F16C, to exercise the skip path).
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:?usage: half-tests.sh ci | nightly <shard> <nshards> | sweep <fmt> <op> <rm>}
cores=${CORES:-$(nproc)}
seed=${SEED:-1}
oracle=tests/.lake/half/half-oracle
halftest=tests/.lake/build/bin/halftest
make -s -C tests/half
mkdir -p tests/.lake
work=$(mktemp -d tests/.lake/half-tests.XXXXXX)
trap 'rm -rf "$work"' EXIT
status=0

# F16C, as the oracle sees it; it must agree with /proc/cpuinfo unless the
# override is set, so that a detection bug cannot silently skip the check.
cpu=$($oracle cpu)
echo "$cpu"
f16c=$(grep -oE 'f16c=[01]' <<<"$cpu" | cut -d= -f2)
if [[ -z "${HALF_ORACLE_NO_F16C:-}" || "${HALF_ORACLE_NO_F16C}" == 0 ]] && [[ -r /proc/cpuinfo ]]; then
  if grep -qw f16c /proc/cpuinfo; then proc=1; else proc=0; fi
  if [[ "$proc" != "$f16c" ]]; then
    echo "ERROR: the oracle reports f16c=$f16c but /proc/cpuinfo says $proc"; exit 3
  fi
fi
if [[ "$f16c" != 1 ]]; then
  echo "SKIP: no F16C: the binary16 hardware self-checks are skipped (Ref against the oracle still runs)"
fi

# run <cmd...>: run one child, keeping its exit status (no pipeline), print
# its summary and mismatch lines, and require its `TOTAL` line.
run() {
  local out=$work/out st=0
  "$@" >"$out" 2>&1 || st=$?
  grep -E '^(TOTAL|MISMATCH|ERROR|SKIP|format |  )' "$out" || true
  if [[ $st -ne 0 ]]; then
    echo "FAIL (exit $st): $*"; tail -5 "$out"; status=1
  elif ! grep -qE '^TOTAL' "$out"; then
    echo "FAIL (no TOTAL summary): $*"; tail -5 "$out"; status=1
  elif grep -qE '^TOTAL.*(failures=[1-9]|errors=[1-9]|bf16hw-vs-bits=[1-9])' "$out"; then
    echo "FAIL (summary reports failures): $*"; status=1
  fi
}

# Whether A can be compared with B for <fmt> <rm>: B exists in the four SSE
# modes (and for the ops that ignore the mode, which are run as rne), and for
# binary16 only with F16C.
has_hw() {
  local fmt=$1 rm=$2
  [[ "$rm" == rna || "$rm" == rod ]] && return 1
  [[ "$fmt" == f16 && "$f16c" != 1 ]] && return 1
  return 0
}

selfcheck_sampled() {
  local n=$1
  for fmt in f16 bf16; do
    if ! has_hw $fmt rne; then echo "SKIP selfcheck $fmt (no F16C)"; continue; fi
    for rm in rne rdn rup rtz; do
      for op in sqrt cvt.f32 cvt.f64; do
        run $oracle selfcheck $fmt $op $rm 0 10000 "$cores"
      done
      for op in add sub mul div from.f32 from.f64; do
        run $oracle selfcheck $fmt $op $rm random "$seed" "$n" "$cores"
      done
    done
    for op in cls neg abs; do
      run $oracle selfcheck $fmt $op rne 0 10000 "$cores"
    done
    for op in min max ucomi comi eq lt le unordered; do
      run $oracle selfcheck $fmt $op rne random "$seed" "$n" "$cores"
    done
  done
}

case "$mode" in
  ci)
    selfcheck_sampled 400000   # 2^22 random per op and mode
    run $halftest ci --seed "$seed"
    ;;
  nightly)
    shard=${2:?shard}; nshards=${3:?nshards}; slice=${4:-0}; nslices=${5:-1}
    total=$((1 << 32))
    per=$(( (total + nshards - 1) / nshards ))
    start=$(( shard * per ))
    count=$(( per < total - start ? per : total - start ))
    sweeps=()
    for fmt in f16 bf16; do
      for op in add sub mul div from.f32; do
        for rm in rne rdn rup rtz rna rod; do sweeps+=("$fmt $op $rm"); done
      done
      for op in min max ucomi comi eq lt le unordered; do sweeps+=("$fmt $op rne"); done
    done
    i=0
    for sw in "${sweeps[@]}"; do
      if (( i++ % nslices != slice )); then continue; fi
      read -r fmt op rm <<<"$sw"
      t0=$(date +%s)
      if has_hw $fmt $rm; then
        run $oracle selfcheck $fmt $op $rm "$(printf %x $start)" "$(printf %x $count)" "$cores"
      else
        echo "SKIP selfcheck $fmt $op $rm (no hardware oracle)"
      fi
      run $halftest sweep --fmt $fmt --op $op --rm $rm --start "$start" --count "$count" \
        --shards "$((cores * 2))"
      echo "  ($fmt $op $rm shard $shard/$nshards took $(( $(date +%s) - t0 )) s)"
    done
    run $halftest ci --seed "$((seed * 1000 + shard))" --pairs 1048576 --spec-n 20000 --quiet
    ;;
  sweep)
    fmt=${2:?fmt}; op=${3:?op}; rm=${4:?rm}
    case "$op" in
      sqrt|cls|neg|abs) full=10000 ;;
      *) full=100000000 ;;
    esac
    t0=$(date +%s)
    if has_hw $fmt $rm; then
      run $oracle selfcheck $fmt $op $rm 0 $full "$cores"
    else
      echo "SKIP selfcheck $fmt $op $rm (no hardware oracle)"
    fi
    t1=$(date +%s)
    echo "  (A against B: $((t1 - t0)) s)"
    run $halftest sweep --fmt $fmt --op $op --rm $rm --shards "$cores"
    echo "  (Ref against A: $(( $(date +%s) - t1 )) s)"
    ;;
  *) echo "unknown mode $mode"; exit 2 ;;
esac
if [[ $status -eq 0 ]]; then echo "half-tests: all passed"; else echo "half-tests: FAILED"; fi
exit $status
