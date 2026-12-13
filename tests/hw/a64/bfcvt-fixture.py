#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# A stand-in for a64float-hw's `sweep bfcvt` command, for testing the
# `a64bfcvt hw` harness (record framing, sharding, the edge input ranges,
# the comparison) on any machine.  It is not an oracle: it is a compact
# transcription of FPConvertBF (Arm ARM, DDI 0487) for the default trap
# setting, used only to drive the harness.  A64_BF_FIXTURE selects a
# defect: ok (default), wrong (one result in 4096 off by one), short (the
# stream stops early), extra (one byte after the last record), trap (one
# record reports a trap), nobf16 (the cpu reply has bf16=0 and sweep gives
# U no-bf16).  It also answers cpu (bf16=1 unless nobf16) and traps (T 0,
# as on Graviton4).
import os, struct, sys

mode = os.environ.get("A64_BF_FIXTURE", "ok")

def bfcvt(fpcr, a):
    rmode = (fpcr >> 22) & 3
    fz = (fpcr >> 24) & 1
    dn = (fpcr >> 25) & 1
    sign = a >> 31
    e = (a >> 23) & 0xFF
    frac = a & 0x7FFFFF
    s = sign << 15
    if e == 0xFF:
        if frac == 0:
            return s | 0x7F80, 0
        snan = not (frac >> 22) & 1
        r = 0x7FC0 if dn else ((a >> 16) | 0x40)
        return r, (0x01 if snan else 0)
    if e == 0:
        if frac == 0:
            return s, 0
        if fz:
            return s, 0x80
        m, be = frac, 0          # biased exponent 0: tiny before rounding
    else:
        m, be = frac | 0x800000, e
    q, rem = m >> 16, m & 0xFFFF   # 7 fraction bits kept, 16 dropped
    fl = 0
    if be == 0 and rem:
        fl |= 0x08
    up = {0: rem > 0x8000 or (rem == 0x8000 and q & 1),
          1: rem != 0 and not sign, 2: rem != 0 and sign, 3: False}[rmode]
    to_inf = {0: True, 1: not sign, 2: bool(sign), 3: False}[rmode]
    q += up
    if q >> 7 and be == 0:
        be = 1
    if q >> 8:
        be, q = be + 1, q >> 1
    if be >= 0xFF:
        return s | (0x7F80 if to_inf else 0x7F7F), fl | 0x14
    if rem:
        fl |= 0x10
    return s | (be << 7) | (q & 0x7F), fl

out = sys.stdout.buffer
for line in sys.stdin:
    t = line.split()
    if t == ["cpu"]:
        out.write(b"C fixture bf16=%d traps=0000()\n" % (0 if mode == "nobf16" else 1))
        out.flush()
    elif t == ["traps"]:
        out.write(b"T 0\n")
        out.flush()
    elif len(t) == 6 and t[0] == "sweep" and t[1] == "bfcvt" and mode == "nobf16":
        out.write(b"U no-bf16 bfcvt\n")
        out.flush()
    elif len(t) == 6 and t[0] == "sweep" and t[1] == "bfcvt":
        fpcr, start, count = int(t[2], 16), int(t[3], 16), int(t[4], 16)
        out.write(b"S %x\n" % count)
        buf = bytearray()
        n = count // 2 if mode == "short" else count
        for i in range(n):
            a = start + i
            r, fl = bfcvt(fpcr, a)
            st = 0
            if mode == "wrong" and a % 4096 == 0:
                r ^= 1
            if mode == "trap" and i == count // 2:
                r, st = int(t[5], 16), 1
            buf += struct.pack("<QII", r, fl, st)
        if mode == "extra":
            buf += b"\0"
        out.write(bytes(buf))
        out.flush()
    else:
        out.write(b"E unknown-op %s\n" % (t[0].encode() if t else b""))
        out.flush()
