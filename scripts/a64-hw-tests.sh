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
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $(uname -m) != aarch64 ]]; then
  echo "a64-hw-tests: needs an AArch64 Linux host (this is $(uname -m))" >&2
  exit 2
fi
make -s -C tests/hw/a64
drv=.lake/hw/a64float-hw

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
