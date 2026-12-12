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
#       Shard <shard> (0-based) of every exhaustive sweep: all 2^32 operand
#       pairs of add, sub, mul, div and all 2^32 binary32 inputs of the
#       narrowing from binary32, for both formats, in the four SSE rounding
#       modes (40 sweeps of 2^32), both A against B and Ref against A; plus
#       the CI suite with a larger sample and a shard-dependent seed.
#       With <nslices> > 1 only the sweeps with index = <slice> mod
#       <nslices> are run, to spread the full coverage over several nights.
#   half-tests.sh sweep <fmt> <op> <rm>
#       One whole 2^32 sweep on this machine (A against B, then Ref against A).
#
# Environment: SEED (default 1), CORES (default nproc).
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:?usage: half-tests.sh ci | nightly <shard> <nshards> | sweep <fmt> <op> <rm>}
cores=${CORES:-$(nproc)}
seed=${SEED:-1}
oracle=.lake/half/half-oracle
make -s -C tests/half
$oracle cpu
status=0

selfcheck_sampled() {
  local n=$1
  for fmt in f16 bf16; do
    for rm in rne rdn rup rtz; do
      for op in sqrt cvt.f32 cvt.f64; do
        $oracle selfcheck $fmt $op $rm 0 10000 "$cores" | grep -E '^(TOTAL SELFCHECK|MISMATCH)' || status=1
      done
      for op in add sub mul div from.f32 from.f64; do
        $oracle selfcheck $fmt $op $rm random "$seed" "$n" "$cores" | grep -E '^(TOTAL SELFCHECK|MISMATCH)' || status=1
      done
    done
  done
}

# `grep` above passes the summary through; a nonzero exit from the oracle
# is caught by checking the summaries for failures.
check_summaries() {
  if grep -qE 'failures=[1-9]|bf16hw-vs-bits=[1-9]|^MISMATCH' "$1"; then status=1; fi
}

case "$mode" in
  ci)
    log=$(mktemp)
    selfcheck_sampled 400000 | tee "$log" || status=1   # 2^22 random per op and mode
    check_summaries "$log"; rm -f "$log"
    .lake/build/bin/halftest ci --seed "$seed" || status=1
    ;;
  nightly)
    shard=${2:?shard}; nshards=${3:?nshards}; slice=${4:-0}; nslices=${5:-1}
    total=$((1 << 32))
    per=$(( (total + nshards - 1) / nshards ))
    start=$(( shard * per ))
    count=$(( per < total - start ? per : total - start ))
    log=$(mktemp)
    i=0
    for fmt in f16 bf16; do
      for op in add sub mul div from.f32; do
        for rm in rne rdn rup rtz; do
          if (( i++ % nslices != slice )); then continue; fi
          t0=$(date +%s)
          $oracle selfcheck $fmt $op $rm "$(printf %x $start)" "$(printf %x $count)" "$cores" \
            | tee -a "$log" || status=1
          .lake/build/bin/halftest sweep --fmt $fmt --op $op --rm $rm --start "$start" \
            --count "$count" --shards "$((cores * 2))" | tee -a "$log" || status=1
          echo "  ($fmt $op $rm shard $shard/$nshards took $(( $(date +%s) - t0 )) s)"
        done
      done
    done
    check_summaries "$log"; rm -f "$log"
    .lake/build/bin/halftest ci --seed "$((seed * 1000 + shard))" --pairs 1048576 --spec-n 20000 \
      --quiet || status=1
    ;;
  sweep)
    fmt=${2:?fmt}; op=${3:?op}; rm=${4:?rm}
    log=$(mktemp)
    t0=$(date +%s)
    $oracle selfcheck $fmt $op $rm 0 100000000 "$cores" | tee "$log" || status=1
    t1=$(date +%s)
    echo "  (A against B: $((t1 - t0)) s)"
    .lake/build/bin/halftest sweep --fmt $fmt --op $op --rm $rm --shards "$cores" | tee -a "$log" || status=1
    echo "  (Ref against A: $(( $(date +%s) - t1 )) s)"
    check_summaries "$log"; rm -f "$log"
    ;;
  *) echo "unknown mode $mode"; exit 2 ;;
esac
exit $status
