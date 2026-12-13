#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The coverage rules of `a64hwdiff`, against a stand-in driver
# (tests/hw/a64/fixture-driver.py) on any machine: a correct driver passes
# (exit 0); a driver that advertises an op and answers it `U` (with any
# reason, including `traps` where no trap enable is requested) must fail
# with exit 4 (budget missed), and a wrong answer with exit 1; `U traps`
# for a trap enable that does not stick is explained and passes.  Needs
# `lake build a64hwdiff`.
set -uo pipefail
cd "$(dirname "$0")/.."
hw=.lake/build/bin/a64hwdiff
drv=tests/hw/a64/fixture-driver.py
bad=0
expect() { # mode model expected-status [envs]
  out=$(A64_FIXTURE=$1 "$hw" --driver "$drv" --model "$2" --n 300 --envs "${4:-default,rz}" --quiet 2>&1); st=$?
  if [[ $st -eq $3 ]]; then echo "ok   fixture=$1 model=$2: exit $st"
  else echo "FAIL fixture=$1 model=$2: exit $st, expected $3"; echo "$out" | tail -5; bad=1; fi
}
for m in ref spec api; do
  expect ok "$m" 0
  expect u-fabs "$m" 4
  expect u-traps "$m" 4
  expect wrong-fabs "$m" 1
  # `U traps` under a trap enable that does not stick is explained
  expect ok "$m" 0 default,ioe,fz-ufe
  expect u-fabs "$m" 4 default,ioe
done
exit $bad
