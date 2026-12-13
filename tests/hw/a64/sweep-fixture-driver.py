#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# A stand-in for a64float-hw's `sweep` command, for testing a64sweep and
# scripts/a64-sweep-tests.sh on any machine (scripts/a64sweep-fixture-test.sh).
# It runs three ops whose results follow directly from the Arm ARM pseudocode:
# fneg_h and fabs_h (FPNeg/FPAbs: the sign bit, no flags) and fcvtzs_h2w
# (FPToFixed, round toward zero: invalid for NaN and infinities, inexact for
# a fraction; the destination W register zero-extended), under FPCR = 0
# only.  It also advertises bfcvt, which it answers only with `U no-bf16`
# (so a sweep of it must be skipped or rejected, never pass).
# A64_FIXTURE selects a defect:
#   ok        every sweep answered correctly;
#   trailing  one byte after the advertised records;
#   extra     one record more than advertised;
#   short     one record fewer than advertised;
#   wrong     record 5 with the low result bit flipped (a mismatch);
#   u-adv     an advertised op answered `U no-bf16` (an unexplained U);
#   bad-count a header with the wrong count, then 1 MiB of records (more
#             than a pipe holds, so the driver blocks unless stopped).
# A64_FIXTURE_BF16=0: a CPU without FEAT_BF16 (`bf16=0`, bfcvt not in the
# `ops` reply).  A64_FIXTURE_FPHP=0: a CPU without FEAT_FP16 (`fphp=0`, no
# half ops advertised, any FPCR with FZ16 answered `U no-fp16`).
import os, struct, sys
from fractions import Fraction

mode = os.environ.get("A64_FIXTURE", "ok")
bf16 = os.environ.get("A64_FIXTURE_BF16", "1")
fphp = os.environ.get("A64_FIXTURE_FPHP", "1")
cpu = ("cpu=0 midr=0 implementer=00 part=000 variant=0 revision=0 hwcap=0 hwcap2=0 "
       "fp=1 fphp=%s asimdhp=%s bf16=%s afp=0 traps=0000(none) fixture=%s" % (fphp, fphp, bf16, mode))
sys.stderr.write("a64float-hw: cpu " + cpu + "\n")
sys.stderr.flush()
half_ops = ["fneg_h", "fabs_h", "fcvtzs_h2w"]
ops = (half_ops if fphp == "1" else []) + (["bfcvt"] if bf16 == "1" else [])


def half(a):
    e, m, s = (a >> 10) & 0x1F, a & 0x3FF, a >> 15
    if e == 0x1F:
        return None if m else ("inf", s)
    v = Fraction(m, 1 << 24) if e == 0 else Fraction(0x400 + m, 1 << 25) * (1 << e)
    return -v if s else v


def run(op, a):
    a &= 0xFFFF
    if op == "fneg_h":
        return a ^ 0x8000, 0
    if op == "fabs_h":
        return a & 0x7FFF, 0
    v = half(a)  # fcvtzs_h2w
    if v is None:
        return 0, 1
    if isinstance(v, tuple):
        return (0x80000000 if v[1] else 0x7FFFFFFF), 1
    t = int(v)  # toward zero; every finite half fits in 32 bits
    return t & 0xFFFFFFFF, (0x10 if t != v else 0)


out = sys.stdout.buffer
for line in sys.stdin:
    t = line.split()
    if not t:
        continue
    if t[0] == "cpu":
        out.write(("C " + cpu + "\n").encode())
    elif t[0] == "ops":
        out.write(("O " + " ".join(ops) + "\n").encode())
    elif t[0] == "traps":
        out.write(b"T 0\n")
    elif t[0] == "sweep" and len(t) in (6, 7):
        op, fpcr, start, count = t[1], int(t[2], 16), int(t[3], 16), int(t[4], 16)
        if fpcr & 0x80000 and fphp == "0":
            out.write(("U no-fp16 %s\n" % op).encode())
        elif op == "bfcvt":
            out.write(b"U no-bf16 bfcvt\n")
        elif op not in ops or fpcr != 0:
            out.write(("E unsupported %s\n" % op).encode())
        elif mode == "u-adv":
            out.write(("U no-bf16 %s\n" % op).encode())
        elif mode == "bad-count":
            out.write(("S %x\n" % (count + 1)).encode())
            out.write(bytes(1 << 20))
        else:
            out.write(("S %x\n" % count).encode())
            n = count + (1 if mode == "extra" else -1 if mode == "short" else 0)
            for i in range(n):
                r, f = run(op, start + i)
                if mode == "wrong" and i == 5:
                    r ^= 1
                out.write(struct.pack("<QII", r, f, 0))
            if mode == "trailing":
                out.write(b"\0")
    else:
        out.write(("E unknown-op %s\n" % t[0]).encode())
    out.flush()
