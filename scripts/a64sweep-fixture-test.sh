#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The rules of `a64sweep` and scripts/a64-sweep-tests.sh, against a stand-in
# driver (tests/hw/a64/sweep-fixture-driver.py) on any machine: a correct
# sweep passes (exit 0); a mismatch exits 1; trailing output after the
# advertised records (one byte, or one record), a short reply, a header
# with the wrong count (the driver then blocked on a full pipe) and an
# unexplained `U` reply to an advertised op are infrastructure errors (exit
# 3); an op the CPU does not advertise (bfcvt without FEAT_BF16, FZ16 without
# FEAT_FP16) is skipped (exit 77, a SKIP line, nothing counted).  The script:
# `one <op> <fpcr> <model>` uses that model (not `pairs`), `nightly`
# rejects out-of-range shards and slices and selections with no sweep, and
# the driver's CPU identification stays in the log.  Needs
# `lake -d tests build a64sweep`.
set -uo pipefail
cd "$(dirname "$0")/.."
bin=tests/.lake/build/bin/a64sweep
drv=tests/hw/a64/sweep-fixture-driver.py
bad=0
# expect <status> <fixture> <bf16> <fphp> <args...>
expect() {
  local want=$1 fx=$2 b=$3 p=$4; shift 4
  out=$(A64_FIXTURE=$fx A64_FIXTURE_BF16=$b A64_FIXTURE_FPHP=$p timeout 120 "$bin" --driver "$drv" --shards 3 "$@" 2>&1); st=$?
  local tag="fixture=$fx bf16=$b fphp=$p $*"
  if [[ $st -ne $want ]]; then echo "FAIL $tag: exit $st, expected $want"; echo "$out" | tail -5; bad=1
  elif [[ $want -eq 0 ]] && ! grep -qE '^TOTAL .* failures=0$' <<<"$out"; then echo "FAIL $tag: no clean TOTAL"; bad=1
  elif [[ $want -eq 77 ]] && ! grep -q '^SKIP' <<<"$out"; then echo "FAIL $tag: exit 77 without SKIP"; bad=1
  elif [[ $want -eq 77 ]] && grep -q '^TOTAL' <<<"$out"; then echo "FAIL $tag: a skip printed TOTAL"; bad=1
  elif [[ -n ${WHY:-} ]] && ! grep -qE "$WHY" <<<"$out"; then echo "FAIL $tag: no /$WHY/"; echo "$out" | tail -3; bad=1
  elif ! grep -q '^CPU C .*midr=' <<<"$out"; then echo "FAIL $tag: no CPU line"; bad=1
  else echo "ok   $tag: exit $st"; fi
}
for m in api ref; do
  expect 0 ok 1 1 --op fneg_h --model $m
  expect 0 ok 1 1 --op fabs_h --model $m --start 0x7c00 --count 0x400
  expect 0 ok 1 1 --op fcvtzs_h2w --model $m
  expect 1 wrong 1 1 --op fcvtzs_h2w --model $m --count 0x100
  expect 3 trailing 1 1 --op fneg_h --model $m --count 0x100
  expect 3 trailing 1 1 --op fneg_h --model $m --count 0x100 --shards 1
  expect 3 extra 1 1 --op fneg_h --model $m --count 0x100
  expect 3 short 1 1 --op fneg_h --model $m --count 0x100
  expect 3 u-adv 1 1 --op fneg_h --model $m --count 0x100
  # bfcvt: advertised but answered `U no-bf16` is an error; not advertised, a skip
  expect 3 ok 1 1 --op bfcvt --model $m --count 0x100
  expect 77 ok 0 1 --op bfcvt --model $m --count 0x100
  WHY='^SKIP: fneg_h not runnable on this CPU: FEAT_FP16 absent' expect 77 ok 1 0 --op fneg_h --model $m --count 0x100
  # FZ16 without FEAT_FP16, on an op the CPU advertises (bfcvt with bf16=1)
  WHY='^SKIP: bfcvt with FZ16 needs FEAT_FP16' expect 77 ok 1 0 --op bfcvt --model $m --fpcr 80000 --count 0x100
  # a header with the wrong count, the driver blocked on a full pipe: stopped, exit 3
  WHY='^ERROR: driver replied "S 101"' expect 3 bad-count 1 1 --op fneg_h --model $m --count 0x100 --shards 1
done

# scripts/a64-sweep-tests.sh against the fixture
sw() { A64_DRIVER=$drv CORES=2 ./scripts/a64-sweep-tests.sh "$@" 2>&1; }
script_expect() { # <status> <grep pattern or -> <args...>
  local want=$1 pat=$2; shift 2
  out=$(sw "$@"); st=$?
  if [[ $st -ne $want ]]; then echo "FAIL a64-sweep-tests $*: exit $st, expected $want"; echo "$out" | tail -5; bad=1
  elif [[ $pat != - ]] && ! grep -qE "$pat" <<<"$out"; then echo "FAIL a64-sweep-tests $*: no /$pat/"; echo "$out" | tail -5; bad=1
  else echo "ok   a64-sweep-tests $*: exit $st"; fi
}
script_expect 0 '^TOTAL op=fneg_h model=ref .*pairs=false .*failures=0' one fneg_h 0 ref
script_expect 0 '^TOTAL op=fcvtzs_h2w model=api .*failures=0' one fcvtzs_h2w 0
script_expect 0 '^a64float-hw: cpu .*midr=' one fneg_h 0 api
script_expect 0 '^CPU C .*hwcap=' one fneg_h 0 api
script_expect 2 - one fneg_h 0 bogus
script_expect 2 - one fneg_h 0 ref api
# advertised and answered `U no-bf16`: a failure; not advertised: skipped, not coverage
script_expect 1 'ERROR: driver replied "U no-bf16 bfcvt"' one bfcvt 0 api
A64_FIXTURE_BF16=0 script_expect 0 '0 sweeps passed, 0 failed, 1 skipped .*' one bfcvt 0 api
script_expect 2 'out of range' nightly 1 16 4 4 api
script_expect 2 'out of range' nightly 16 16
script_expect 2 'nshards must be' nightly 0 0
script_expect 2 'not a number' nightly -1 16
script_expect 2 'schedules no sweep' nightly 1 16 60 64 api
script_expect 2 - nightly 0 16 3 api
script_expect 2 'shard 16 out of range' nightly 016 16   # decimal, not octal 14
script_expect 2 'slice 9 out of range' nightly 0 16 09 4
[[ $bad -eq 0 ]] && echo "a64sweep fixture tests: all passed" || echo "a64sweep fixture tests: FAILED"
exit $bad
