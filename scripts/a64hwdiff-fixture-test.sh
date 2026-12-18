#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The coverage rules of `a64hwdiff`, against a stand-in driver
# (tests/hw/a64/fixture-driver.py) on any machine: a correct driver passes
# (exit 0); a driver that advertises an op and answers it `U` (with any
# reason, including `traps` where no trap enable is requested) must fail
# with exit 4 (budget missed), and a wrong answer with exit 1; `U traps`
# for a trap enable that does not stick is explained and passes, and so is
# `U no-fp16` for a command setting FZ16 on a CPU without FEAT_FP16 (fphp=0);
# any other `U no-fp16` fails.  On a machine where the trap enables stick
# (fixture traps-ok) the trap settings are run and checked, and a trap the
# specification does not permit is a mismatch (traps-trap, exit 1); a
# comparison that really traps is answered `F` and accepted (traps-cmp),
# and one whose trap FPSR gains a flag not raised is rejected
# (traps-cmp-bad).  Needs
# `lake -d tests build a64hwdiff`.
set -uo pipefail
cd "$(dirname "$0")/.."
hw=tests/.lake/build/bin/a64hwdiff
drv=tests/hw/a64/fixture-driver.py
bad=0
expect() { # mode model expected-status [envs]   (FPHP: the fixture's fphp)
  # N: random inputs per op and setting; EXTRA: more options (word-split)
  out=$(A64_FIXTURE=$1 A64_FIXTURE_FPHP=${FPHP:-1} "$hw" --driver "$drv" --model "$2" --n "${N:-300}" ${EXTRA:-} --envs "${4:-default,rz}" --quiet 2>&1); st=$?
  local tag="fixture=$1 fphp=${FPHP:-1} model=$2 envs=${4:-default,rz}"
  if [[ $st -eq $3 ]]; then echo "ok   $tag: exit $st"
  else echo "FAIL $tag: exit $st, expected $3"; echo "$out" | tail -5; bad=1; fi
}
for m in ref spec api; do
  expect ok "$m" 0
  expect u-fabs "$m" 4
  expect u-traps "$m" 4
  expect wrong-fabs "$m" 1
  # `U traps` under a trap enable that does not stick is explained
  expect ok "$m" 0 default,ioe,fz-ufe
  expect u-fabs "$m" 4 default,ioe
  # `U no-fp16` is explained only by FZ16 on a CPU without FEAT_FP16
  FPHP=0 expect ok "$m" 0 default,fz16
  FPHP=0 expect u-nofp16 "$m" 4 default,fz16
  FPHP=1 expect fz16-u "$m" 4 default,fz16
  # a machine that takes traps: trap settings are checked, not uncovered
  expect traps-ok "$m" 0 default,ioe,all-traps,rz-fz-dn-all-traps
  expect traps-trap "$m" 1 default,ioe
  N=10 EXTRA=--no-corpus expect traps-ok "$m" 0 traps
  # a valid trap reply for a command that traps (fcmpe_s under IOE, IDE)
  # is checked against the permitted trap states, end to end
  expect traps-cmp "$m" 0 default,ioe,ide,fz-ide-ioe,all-traps
  N=10 EXTRA=--no-corpus expect traps-cmp "$m" 0 traps
  expect traps-cmp-bad "$m" 1 default,ioe,fz-ide-ioe
done
exit $bad
