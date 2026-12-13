#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# AArch64 hardware tests.  Builds the A64 driver (tests/hw/a64), checks that
# every stub holds the instruction its name says, prints the CPU (MIDR_EL1,
# HWCAPs, trap support) and runs the driver's built-in known-answer
# self-check, derived by hand from the Arm ARM.  Exits nonzero on any FAIL.
# Must run on an AArch64 Linux machine.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $(uname -m) != aarch64 ]]; then
  echo "a64-hw-tests: needs an AArch64 Linux host (this is $(uname -m))" >&2
  exit 2
fi
make -s -C tests/hw/a64
drv=.lake/hw/a64float-hw
echo cpu | "$drv"
echo traps | "$drv"
"$drv" --selfcheck
