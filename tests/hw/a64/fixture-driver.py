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
#              CPU reports FEAT_FP16;
#   traps-ok   a machine where every trap enable sticks: commands with trap
#              enables are run (fneg_s and fabs_s raise nothing, so never trap);
#   traps-trap as traps-ok, but fabs_s with a trap enable set answers a trap
#              (`F v0 <preload> <fpsr> inv`) that the specification does not permit.
# A64_FIXTURE_FPHP=0 makes it a CPU without FEAT_FP16 (`fphp=0`), which, as
# the real driver, answers `U no-fp16` to any command setting FZ16.
import os, sys
mode = os.environ.get("A64_FIXTURE", "ok")
trapping = mode in ("traps-ok", "traps-trap")
tmask = "9f00" if trapping else "0"
tnames = "9f00(ioe,dze,ofe,ufe,ixe,ide)" if trapping else "0000(none)"
fphp = os.environ.get("A64_FIXTURE_FPHP", "1")
out = sys.stdout
for line in sys.stdin:
    t = line.split()
    if not t:
        continue
    if t[0] == "cpu":
        print("C cpu=0 midr=0 implementer=0 part=0 variant=0 revision=0 hwcap=0 hwcap2=0 "
              "fp=1 fphp=" + fphp + " asimdhp=" + fphp + " bf16=1 afp=0 traps=" + tnames + " fixture=" + mode)
    elif t[0] == "traps":
        print("T " + tmask)
    elif t[0] == "ops":
        print("O fneg_s fabs_s")
    elif t[0] in ("fneg_s", "fabs_s") and len(t) == 6:
        a = int(t[2], 16) & 0xFFFFFFFF
        fpsr = int(t[5], 16)
        fpcr = int(t[1], 16)
        if fpcr & 0x80000 and (fphp == "0" or mode == "fz16-u"):
            print("U no-fp16 " + t[0])
        elif fpcr & 0x9F00 and not trapping:
            # as the real driver on a machine where no trap enable sticks
            print("U traps " + t[0])
        elif fpcr & 0x9F00 and mode == "traps-trap" and t[0] == "fabs_s":
            print("F v0 a5a5a5a5a5a5a5a5 %x inv" % fpsr)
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
