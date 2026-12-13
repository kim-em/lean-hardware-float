#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# A stand-in for a64float-hw, for testing the harness's coverage rules
# (scripts/a64hwdiff-fixture-test.sh), runnable on any machine.  It
# advertises two ops, fneg_s and fabs_s, which are pure sign-bit operations
# (Arm ARM FPNeg/FPAbs: no flags, no FPCR effect), and answers them in the
# driver's protocol, on a machine where no trap enable sticks (a request
# for one is answered `U traps`).  A64_FIXTURE selects a defect:
#   ok         every command answered correctly;
#   u-fabs     fabs_s answers `U bogus` to every command (advertised, never run);
#   u-traps    fabs_s answers `U traps` although no trap enable is requested;
#   wrong-fabs fabs_s answers with the sign bit flipped (a plain mismatch);
#   u-nofp16   fabs_s answers `U no-fp16` to every command, FZ16 or not;
#   fz16-u     a command setting FZ16 is answered `U no-fp16` although the
#              CPU reports FEAT_FP16.
# A64_FIXTURE_FPHP=0 makes it a CPU without FEAT_FP16 (`fphp=0`), which, as
# the real driver, answers `U no-fp16` to any command setting FZ16.
import os, sys
mode = os.environ.get("A64_FIXTURE", "ok")
fphp = os.environ.get("A64_FIXTURE_FPHP", "1")
out = sys.stdout
for line in sys.stdin:
    t = line.split()
    if not t:
        continue
    if t[0] == "cpu":
        print("C cpu=0 midr=0 implementer=0 part=0 variant=0 revision=0 hwcap=0 hwcap2=0 "
              "fp=1 fphp=" + fphp + " asimdhp=" + fphp + " bf16=1 afp=0 traps=0000(none) fixture=" + mode)
    elif t[0] == "traps":
        print("T 0")
    elif t[0] == "ops":
        print("O fneg_s fabs_s")
    elif t[0] in ("fneg_s", "fabs_s") and len(t) == 6:
        a = int(t[2], 16) & 0xFFFFFFFF
        fpsr = int(t[5], 16)
        fpcr = int(t[1], 16)
        if fpcr & 0x80000 and (fphp == "0" or mode == "fz16-u"):
            print("U no-fp16 " + t[0])
        elif fpcr & 0x9F00:
            # as the real driver on a machine where no trap enable sticks
            print("U traps " + t[0])
        elif t[0] == "fabs_s" and mode == "u-nofp16":
            print("U no-fp16 fabs_s")
        elif t[0] == "fneg_s":
            print("R %x %x" % (a ^ 0x80000000, fpsr))
        elif mode == "u-fabs":
            print("U bogus fabs_s")
        elif mode == "u-traps":
            print("U traps fabs_s")
        elif mode == "wrong-fabs":
            print("R %x %x" % ((a & 0x7FFFFFFF) ^ 0x80000000, fpsr))
        else:
            print("R %x %x" % (a & 0x7FFFFFFF, fpsr))
    else:
        print("E unknown-op " + t[0])
    out.flush()
