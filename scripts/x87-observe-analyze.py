#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Analysis of the milestone 20d x87 observation reports (tests/hw/x87/obs.c).

Usage: x87-observe-analyze.py <report-dir> [<other-report-dir>]

Reads pc.txt, pcb.txt (if present), other.txt, unmasked.txt and c1.txt
from <report-dir> and
writes a plain-text analysis to stdout.  The reference is exact rational
arithmetic (fractions) with the rounding written out here; the hardware is
a black box.  With a second directory, the two report sets are also
compared case by case (a cross-vendor diff).
"""
import os
import sys
from fractions import Fraction
from math import isqrt

EMIN = -16382          # extended emin
QEXT = -16445          # the extended subnormal quantum exponent
BIAS = 24576           # the SDM's bias adjust for unmasked OE/UE (extended)

# ---------------------------------------------------------------- values

def p80(s):
    se, m = s.split(':')
    return int(se, 16), int(m, 16)


def f80(se, m):
    return '%04x:%016x' % (se, m)


def dec80(se, m):
    """('num', Fraction) | ('zero', sign) | ('inf', sign) | ('nan', quiet) | ('unsup',)"""
    s, e = se >> 15, se & 0x7fff
    if e == 0x7fff:
        if m >> 63 == 0:
            return ('unsup',)
        if m & ((1 << 63) - 1) == 0:
            return ('inf', s)
        return ('nan', (m >> 62) & 1)
    if e != 0 and m >> 63 == 0:
        return ('unsup',)
    if m == 0:
        return ('zero', s)
    v = Fraction(m) * Fraction(2) ** ((e if e else 1) - 16383 - 63)
    return ('num', -v if s else v)


def is_den80(se, m):
    return (se & 0x7fff) == 0 and m != 0


def decb(op, bw, h):
    """b operand of a memory form as a Fraction (None for NaN/inf)."""
    v = int(h, 16)
    if '_mi' in op:
        bits = 16 if op.endswith('16') else 32
        if v >> (bits - 1):
            v -= 1 << bits
        return Fraction(v), False
    if bw == 4:
        s, e, f = v >> 31, (v >> 23) & 0xff, v & 0x7fffff
        if e == 0xff:
            return None, False
        x = Fraction(f, 1 << 23) * Fraction(2) ** -126 if e == 0 else Fraction((1 << 23) | f, 1 << 23) * Fraction(2) ** (e - 127)
        return (-x if s else x), (e == 0 and f != 0)
    s, e, f = v >> 63, (v >> 52) & 0x7ff, v & ((1 << 52) - 1)
    if e == 0x7ff:
        return None, False
    x = Fraction(f, 1 << 52) * Fraction(2) ** -1022 if e == 0 else Fraction((1 << 52) | f, 1 << 52) * Fraction(2) ** (e - 1023)
    return (-x if s else x), (e == 0 and f != 0)


def enc80(v, zsign=0):
    """Fraction on the extended grid -> (se, m); None if not on the grid."""
    if v == 0:
        return (zsign << 15, 0)
    s = 1 if v < 0 else 0
    a = -v if s else v
    e = ilog2(a)
    if e >= EMIN:
        q = Fraction(2) ** (e - 63)
        m = a / q
        if m.denominator != 1 or e > 16383:
            return None
        return ((s << 15) | (e + 16383), int(m))
    m = a / Fraction(2) ** QEXT
    if m.denominator != 1:
        return None
    return (s << 15, int(m))


def ilog2(a):
    """floor(log2 a) for a positive Fraction."""
    n, d = a.numerator, a.denominator
    e = n.bit_length() - d.bit_length()
    if e >= 0:
        if n < d << e:
            e -= 1
    else:
        if n << -e < d:
            e -= 1
    return e


class Exact:
    """A positive exact value: a Fraction, or the square root of one."""
    def __init__(self, r, sqrt=False):
        self.r, self.sqrt = r, sqrt

    def ilog2(self):
        return ilog2(self.r) // 2 if self.sqrt else ilog2(self.r)

    def scaled(self, q):
        """(n, c): n = floor(x / 2^q), c = sign of (frac - 1/2), exact flag"""
        if not self.sqrt:
            y = self.r / Fraction(2) ** q
            n = y.numerator // y.denominator
            rem = y - n
            return n, (rem > Fraction(1, 2)) - (rem < Fraction(1, 2)), rem == 0
        y = self.r / Fraction(4) ** q
        n = isqrt(y.numerator // y.denominator)
        h = (Fraction(2 * n + 1, 2)) ** 2
        return n, (y > h) - (y < h), y == n * n


def round_mag(x, neg, p, qmin, rc):
    """Round |x| (an Exact) to p significant bits, quantum >= 2^qmin (qmin
    None: unbounded), exponent unbounded above.  Returns a Fraction >= 0."""
    e = x.ilog2()
    q = e - p + 1
    if qmin is not None and q < qmin:
        q = qmin
    n, c, ex = x.scaled(q)
    if not ex:
        if rc == 0:
            up = c > 0 or (c == 0 and n & 1)
        elif rc == 3:
            up = False
        else:
            up = (rc == 2) != neg
        if up:
            n += 1
    return Fraction(n) * Fraction(2) ** q


def overflow_value(neg, p, rc):
    big = Fraction((1 << p) - 1) * Fraction(2) ** (16384 - p)
    if rc == 0:
        return None
    if rc == 3:
        return big
    if (rc == 2) != neg:
        return None
    return big

# --------------------------------------------------------------- parsing

def read(path):
    cpu, rows = [], []
    with open(path) as f:
        for line in f:
            if line.startswith('#'):
                cpu.append(line.rstrip())
                continue
            rows.append(line.split())
    return cpu, rows


def kv(fields):
    d = {}
    if fields and fields[0].startswith('['):
        d['case'] = fields[0][1:-1]
        fields = fields[1:]
    d['op'] = fields[0]
    for t in fields[1:]:
        k, _, v = t.partition('=')
        d[k] = v
    return d

# ------------------------------------------------------------------- pc

PCBITS = {0: 24, 2: 53, 3: 64}
RCN = ['near', 'down', 'up', 'zero']


def exact_op(op, a, b):
    """Exact result of the arithmetic op (Fraction or Exact-sqrt) given
    a = ST(0) value and b = ST(1) or memory value; None if not numeric."""
    base = op.split('_')[0].rstrip('p') if not op.startswith('fsqrt') else 'fsqrt'
    if op in ('faddp', 'fmulp', 'fsubp', 'fsubrp', 'fdivp', 'fdivrp'):
        base = op[:-1]
        form = 'sti0'
    else:
        form = op.split('_')[1] if '_' in op else ''
    if base == 'fsqrt':
        return ('sqrt', a)
    rev = form == 'sti0'
    if base == 'fadd':
        return a + b
    if base == 'fmul':
        return a * b
    if base == 'fsub':
        return (b - a) if rev else (a - b)
    if base == 'fsubr':
        return (a - b) if rev else (b - a)
    if base == 'fdiv':
        return (b / a) if rev else (a / b)
    if base == 'fdivr':
        return (a / b) if rev else (b / a)
    raise ValueError(op)


def operands(op, ah, bh):
    se, m = p80(ah)
    da = dec80(se, m)
    den = is_den80(se, m)
    if bh == '-':
        return da, None, den
    if ':' in bh:
        bse, bm = p80(bh)
        return da, dec80(bse, bm), den or is_den80(bse, bm)
    bw = 4 if op.endswith('32') else 8 if op.endswith('64') else 2
    v, bden = decb(op, bw, bh)
    if v is None:
        return da, ('nan', 0), den
    return da, (('zero', 0) if v == 0 else ('num', v)), den or bden


def val(d):
    return d[1] if d[0] == 'num' else Fraction(0)


def candidates(p):
    """name -> function(x Exact, neg, rc) -> Fraction magnitude or None (overflow handled outside)."""
    if p == 64:
        return {'ext': lambda x, n, rc: round_mag(x, n, 64, QEXT, rc)}
    return {
        'A:p,emin-ext,q=2^(emin-p+1)': lambda x, n, rc: round_mag(x, n, p, EMIN - p + 1, rc),
        'B:p,q>=2^-16445': lambda x, n, rc: round_mag(x, n, p, QEXT, rc),
        'C:p-unbounded-then-ext-grid': lambda x, n, rc: round_mag(Exact(round_mag(x, n, p, None, rc)), n, 64, QEXT, rc),
        'D:ext-grid-then-p': lambda x, n, rc: round_mag(Exact(round_mag(x, n, 64, QEXT, rc)), n, p, QEXT, rc),
        'E:ext-grid-only(PC ignored)': lambda x, n, rc: round_mag(x, n, 64, QEXT, rc),
    }


def analyze_pc(rows, out, title='pc'):
    stats = {}
    ex = {}
    flagstats = {}
    flagex = {}
    for r in rows:
        op, cw, ah, bh, dh, swh = r
        cw, sw = int(cw, 16), int(swh, 16)
        pc, rc = (cw >> 8) & 3, (cw >> 10) & 3
        p = PCBITS[pc]
        da, db, den = operands(op, ah, bh)
        if da[0] not in ('num', 'zero') or (db is not None and db[0] not in ('num', 'zero')):
            continue
        a = val(da)
        b = val(db) if db is not None else None
        if op == 'fsqrt' and a < 0:
            continue
        if op.startswith('fdiv') and ((exact_op(op, a, Fraction(1)) if False else False)):
            pass
        try:
            x = exact_op(op, a, b)
        except ZeroDivisionError:
            continue
        if isinstance(x, tuple):
            if x[1] == 0:
                continue
            X, neg, xv = Exact(x[1], True), False, None
        else:
            if x == 0:
                continue
            neg = x < 0
            X = Exact(-x if neg else x)
            xv = x
        e = X.ilog2()
        region = 'tiny' if e < EMIN else 'overflow?' if e >= 16383 - 0 else 'normal'
        if e >= 16383:
            region = 'near-overflow'
        dse, dm = p80(dh)
        cands = candidates(p)
        for name, fn in cands.items():
            unb = round_mag(X, neg, p, None, rc)
            if unb >= Fraction(2) ** 16384:
                mag = overflow_value(neg, p, rc)
                pred = ((1 if neg else 0) << 15 | 0x7fff, 1 << 63) if mag is None else enc80(-mag if neg else mag)
                reg = 'overflow'
            else:
                mag = fn(X, neg, rc)
                if mag >= Fraction(2) ** 16384:
                    pred = ((1 if neg else 0) << 15 | 0x7fff, 1 << 63)
                else:
                    pred = enc80(-mag if neg else mag, 1 if neg else 0)
                reg = region
            key = (pc, reg, name)
            ok = pred == (dse, dm)
            stats.setdefault(key, [0, 0])[0 if ok else 1] += 1
            if not ok and len(ex.setdefault(key, [])) < 4:
                ex[key].append('%s cw=%04x a=%s b=%s hw=%s cand=%s' % (op, cw, ah, bh, dh, f80(*pred) if pred else 'off-grid'))
        # flags: against the observed result (whatever it is)
        dv = dec80(dse, dm)
        if dv[0] == 'num':
            res = dv[1]
            inexact = (res != xv) if xv is not None else not (res > 0 and res * res == x[1])
            if xv is not None:
                upmag = abs(res) > abs(xv)
            else:
                upmag = res * res > x[1]
        elif dv[0] == 'inf':
            inexact, upmag = True, True
        else:
            inexact, upmag = True, False
        ovf = round_mag(X, neg, p, None, rc) >= Fraction(2) ** 16384
        t_before = e < EMIN
        t_after_p = round_mag(X, neg, p, None, rc) < Fraction(2) ** EMIN
        t_after_64 = round_mag(X, neg, 64, None, rc) < Fraction(2) ** EMIN
        obs = {'PE': bool(sw & 0x20), 'UE': bool(sw & 0x10), 'OE': bool(sw & 0x08), 'C1': bool(sw & 0x200),
               'DE': bool(sw & 0x02)}
        preds = {'PE': inexact, 'OE': ovf, 'C1': inexact and upmag, 'DE': den,
                 'UE[before]': t_before and inexact, 'UE[after,p]': t_after_p and inexact,
                 'UE[after,64]': t_after_64 and inexact}
        for k, pv in preds.items():
            o = obs[k.split('[')[0]]
            key = (pc, region if not ovf else 'overflow', k)
            flagstats.setdefault(key, [0, 0])[0 if o == pv else 1] += 1
            if o != pv and len(flagex.setdefault(key, [])) < 3:
                flagex[key].append('%s cw=%04x a=%s b=%s hw=%s sw=%04x' % (op, cw, ah, bh, dh, sw))
    out.append('== %s: result against each candidate rounding (agree / disagree) ==' % title)
    for key in sorted(stats):
        a, d = stats[key]
        out.append('PC=%d %-14s %-30s agree=%d disagree=%d' % (key[0], key[1], key[2], a, d))
        for s in ex.get(key, [])[:3]:
            out.append('    e.g. ' + s)
    out.append('')
    out.append('== %s: flags and C1 against predictions (agree / disagree) ==' % title)
    for key in sorted(flagstats):
        a, d = flagstats[key]
        out.append('PC=%d %-14s %-14s agree=%d disagree=%d' % (key[0], key[1], key[2], a, d))
        for s in flagex.get(key, [])[:2]:
            out.append('    e.g. ' + s)
    out.append('')

# ---------------------------------------------------------------- other

def analyze_other(rows, out):
    """Report lines under PC 00/10 that differ from PC 11 (same RC, op, operands)."""
    base, diffs, n = {}, [], 0
    recs = [kv(r) for r in rows]
    for d in recs:
        cw = int(d['cw'], 16)
        if (cw >> 8) & 3 == 3:
            base[(d['op'], cw & ~0x300, d['a'], d['b'])] = d
    for d in recs:
        cw = int(d['cw'], 16)
        if (cw >> 8) & 3 == 3:
            continue
        n += 1
        b = base[(d['op'], cw & ~0x300, d['a'], d['b'])]
        fields = ['sw', 'R7', 'R6', 'mem', 'rfl']
        dd = [f for f in fields if d[f] != b[f]]
        if dd:
            diffs.append('%s cw=%s a=%s b=%s: ' % (d['op'], d['cw'], d['a'], d['b']) +
                         ' '.join('%s %s->%s' % (f, b[f], d[f]) for f in dd))
    ops = sorted({d['op'] for d in recs})
    out.append('== other: instructions outside the seven, PC 00/10 against PC 11 ==')
    out.append('ops: ' + ' '.join(ops))
    out.append('lines under PC 00/10: %d; differing from PC 11: %d' % (n, len(diffs)))
    for s in diffs[:40]:
        out.append('    ' + s)
    out.append('')

# ------------------------------------------------------------- unmasked

FL = ['IE', 'DE', 'ZE', 'OE', 'UE', 'PE']


def flags(sw):
    s = [FL[i] for i in range(6) if sw >> i & 1]
    return '+'.join(s) if s else '-'


def dest_of(op):
    if op.endswith('_st0i'):
        return 'R6'
    if op.startswith(('fst', 'fist', 'fisttp')):
        return 'mem'
    if op.startswith(('fcom', 'fucom')):
        return None
    return 'R7'


def orig_of(d):
    """What the destination held before the instruction."""
    op = d['op']
    if op.startswith(('fld', 'fild')):
        return '7fff:a5a5a5a5a5a5a5a5'
    if op.endswith('_st0i'):
        return d['a']
    if op.endswith('_sti0') or op in ('faddp', 'fmulp', 'fsubp', 'fsubrp', 'fdivp', 'fdivrp'):
        return d['b']
    if op.startswith(('fst', 'fist', 'fisttp')):
        w = {'16': 4, '32': 8, '64': 16, '80': 20}[op[-2:]]
        if op.startswith('fst') and not op.startswith('fstp80'):
            return {'32': '7f8a5a5a', '64': '7ff5a5a5a5a5a5a5'}[op[-2:]]
        if op == 'fstp80':
            return '7fff:a5a5a5a5a5a5a5a5'
        return {'16': '5a5a', '32': '7f8a5a5a', '64': '7ff5a5a5a5a5a5a5'}[op[-2:]]
    return d['a']


def biased(h, k):
    se, m = p80(h)
    e = se & 0x7fff
    if e == 0 or e == 0x7fff:
        return None
    e2 = e + k
    if not 0 < e2 < 0x7fff:
        return None
    return f80((se & 0x8000) | e2, m)


def classify(d, masked):
    dst = dest_of(d['op'])
    if dst is None:
        return 'n/a'
    v = d[dst]
    if masked is not None and v == masked[dst]:
        if v == orig_of(d):
            return 'masked-result(=unchanged)'
        return 'masked-result'
    if v == orig_of(d):
        return 'unchanged'
    if dst != 'mem':
        for k, nm in ((-BIAS, 'bias-'), (BIAS, 'bias+')):
            if masked is not None and biased(masked[dst], k) == v:
                return nm + '(masked result rebiased)'
        return 'other(%s)' % v
    return 'other(%s)' % v


def iclass(op):
    if op.endswith(('_st0i', '_sti0')) or op in ('faddp', 'fmulp', 'fsubp', 'fsubrp', 'fdivp', 'fdivrp'):
        return 'arith-reg'
    if '_m32' in op or '_m64' in op:
        return 'cmp-mem' if op.startswith('fcom') else 'arith-m32/m64'
    if '_mi' in op:
        return 'arith-mint'
    if op.startswith(('fcomi', 'fucomi')):
        return 'fcomi/fucomi'
    if op.startswith(('fcom', 'fucom')):
        return 'fcom/fucom'
    if op in ('fld32', 'fld64'):
        return op
    if op.startswith('fild'):
        return 'fild'
    if op.startswith('fst') and op != 'fstp80':
        return 'fst/fstp m' + op[-2:]
    if op.startswith('fisttp'):
        return 'fisttp'
    if op.startswith('fist'):
        return 'fist/fistp'
    return op


def unm_set(cw):
    m = cw & 0x3f
    s = [FL[i] for i in range(6) if not m >> i & 1]
    return '+'.join(s) if s else 'none'


def analyze_unmasked(rows, out, title):
    recs = [kv(r) for r in rows]
    masked = {}
    for d in recs:
        cw = int(d['cw'], 16)
        if cw & 0x3f == 0x3f:
            masked[(d['case'], d['op'], d['a'], d['b'], cw & 0xf00)] = d
    out.append('== %s: per case, the outcome under each control word ==' % title)
    out.append('cell: cw unmasked-set : flags(sw at once) [ES] [F=fault at fwait] C1 C3C2C0 TOP dest-class')
    groups = {}
    for d in recs:
        groups.setdefault((d['case'], d['op'], d['a'], d['b']), []).append(d)
    checks = {}
    tally = {}

    def chk(name, ok, d, extra=''):
        c = checks.setdefault(name, [0, 0, []])
        c[0 if ok else 1] += 1
        if not ok and len(c[2]) < 4:
            c[2].append('[%s] %s cw=%s a=%s b=%s sw=%s R7=%s R6=%s mem=%s %s' % (
                d['case'], d['op'], d['cw'], d['a'], d['b'], d['sw'], d['R7'], d['R6'], d['mem'], extra))

    for (case, op, _a, _b), ds in groups.items():
        cells = []
        for d in ds:
            cw = int(d['cw'], 16)
            sw = int(d['sw'], 16)
            m = masked.get((case, op, d['a'], d['b'], cw & 0xf00))
            cl = classify(d, m)
            cc = '%d%d%d' % (sw >> 14 & 1, sw >> 10 & 1, sw >> 8 & 1)
            cells.append('%s %s: %s%s%s C1=%d cc=%s top=%d %s%s' % (
                d['cw'], unm_set(cw), flags(sw), ' ES' if sw & 0x80 else '', ' F' if d['fault'] == '1' else '',
                sw >> 9 & 1, cc, sw >> 11 & 7, cl, (' rfl=' + d['rfl']) if op.startswith(('fcomi', 'fucomi')) else ''))
            # automated checks against PLAN / SDM statements
            pend = (sw & 0x3f) & ~cw & 0x3f
            fault = d['fault'] == '1'
            chk('fault iff an unmasked flag is set', fault == bool(pend), d)
            chk('ES iff an unmasked flag is set', bool(sw & 0x80) == bool(pend), d)
            chk('B equals ES', bool(sw & 0x8000) == bool(sw & 0x80), d)
            if fault:
                chk('fault at the fwait (0x9b), context image = stub image', d['at'] == '9b' and d['same'] == '1', d)
                chk('context status word = fnstsw at once', d['fsw'] == d['sw'], d)
            if m is None or dest_of(op) is None and not op.startswith(('fcom', 'fucom')):
                continue
            msw = int(m['sw'], 16)
            if pend & 0x01:
                if dest_of(op):
                    chk('IE unmasked: destination unchanged', cl.startswith('unchanged') or cl == 'masked-result(=unchanged)', d)
                else:
                    chk('IE unmasked comparison: C3 C2 C0 unchanged (preset 1 0 1) [PLAN/SDM expectation]', (sw & 0x4500) == 0x4100, d)
                    if op.startswith(('fcomi', 'fucomi')):
                        chk('IE unmasked fcomi/fucomi: RFLAGS ZF PF CF not written [PLAN/SDM expectation]', d['rfl'] != m['rfl'], d,
                            'masked rfl=' + m['rfl'] + ' rfl=' + d['rfl'])
                    chk('IE unmasked comparison: TOP as masked (pops happen) [hypothesis]', (sw >> 11 & 7) == (msw >> 11 & 7), d)
            elif pend & 0x04:
                chk('ZE unmasked: destination unchanged', cl.startswith('unchanged'), d)
            elif pend & 0x02 and not pend & 0x38:
                if dest_of(op):
                    chk('DE unmasked (alone): destination = masked result [hypothesis; holds for fld m32/m64 only]', cl.startswith('masked-result'), d)
            elif pend & 0x18:
                if dest_of(op) == 'mem':
                    chk('OE/UE unmasked, memory destination: not written', cl.startswith('unchanged'), d)
                elif dest_of(op):
                    chk('OE/UE unmasked, register destination: written (not unchanged)', not cl.startswith('unchanged'), d)
            elif pend & 0x20:
                if dest_of(op):
                    chk('PE unmasked (alone): destination = masked result', cl.startswith('masked-result'), d)
                    chk('PE unmasked (alone): C1 as masked', (sw & 0x200) == (msw & 0x200), d)
            if not pend:
                chk('nothing pending: same outcome as all masked', d['sw'] == m['sw'] and (dest_of(op) is None or d[dest_of(op)] == m[dest_of(op)]), d)
            if pend:
                key = (unm_set(cw) if unm_set(cw) != 'IE+DE+ZE+OE+UE+PE' else 'all', iclass(op), flags(msw & 0x3f))
                c1 = 'C1=%d(masked %d)' % (sw >> 9 & 1, msw >> 9 & 1)
                topd = 'TOP as masked' if (sw >> 11 & 7) == (msw >> 11 & 7) else 'TOP %d (masked %d)' % (sw >> 11 & 7, msw >> 11 & 7)
                cc = ''
                if dest_of(op) is None:
                    cc = ' cc=%d%d%d(masked %d%d%d)' % (sw >> 14 & 1, sw >> 10 & 1, sw >> 8 & 1, msw >> 14 & 1, msw >> 10 & 1, msw >> 8 & 1)
                    if op.startswith(('fcomi', 'fucomi')):
                        cc += ' rfl=%s(masked %s)' % (d['rfl'], m['rfl'])
                o = '%s | flags %s | %s | %s%s' % (cl if not cl.startswith('other') else 'other',
                                                   flags(sw & 0x3f), c1, topd, cc)
                t = tally.setdefault(key, {})
                if o not in t:
                    t[o] = [0, '[%s] %s cw=%s a=%s b=%s sw=%s R7=%s R6=%s mem=%s' % (
                        d['case'], op, d['cw'], d['a'], d['b'], d['sw'], d['R7'], d['R6'], d['mem'])]
                t[o][0] += 1
        out.append('[%s] %s a=%s b=%s' % (case, op, ds[0]['a'], ds[0]['b']))
        for c in cells:
            out.append('    ' + c)
    out.append('')
    out.append('== %s: outcome tallies with an exception pending, by unmasked set, instruction class and masked flags ==' % title)
    out.append('outcome: destination | flags at once | C1 | TOP [| condition codes] : count, first example')
    for key in sorted(tally):
        out.append('unmasked=%s class=%s masked-flags=%s' % key)
        for o, (n, e) in sorted(tally[key].items()):
            out.append('    %-110s : %d  e.g. %s' % (o, n, e))
    out.append('')
    out.append('== %s: checks (agree / disagree) ==' % title)
    for k, (a, dn, exs) in checks.items():
        out.append('%-75s agree=%d disagree=%d' % (k, a, dn))
        for e in exs:
            out.append('    e.g. ' + e)
    out.append('')
    return recs


def analyze_c1_bias(rows, out, title='c1'):
    """Register destinations under unmasked OE/UE: the value against the
    exact result scaled by 2^-+24576 and rounded at PC's precision."""
    stats, ex = {}, {}
    for r in rows:
        d = kv(r)
        if not d['op'].startswith(('fmul', 'fdiv', 'fadd', 'fsub')):
            continue
        cw, sw = int(d['cw'], 16), int(d['sw'], 16)
        unm = ~cw & 0x3f
        pc, rc = (cw >> 8) & 3, (cw >> 10) & 3
        p = PCBITS[pc]
        da, db, den = operands(d['op'], d['a'], d['b'])
        if da[0] not in ('num', 'zero') or db[0] not in ('num', 'zero') or (den and unm & 0x02):
            continue
        try:
            x = exact_op(d['op'], val(da), val(db))
        except ZeroDivisionError:
            continue
        if x == 0:
            continue
        neg = x < 0
        X = Exact(abs(x))
        e = X.ilog2()
        dst = dest_of(d['op'])
        hv = d[dst]
        hse, hm = p80(hv)
        # which exception applies
        unb = round_mag(X, neg, p, None, rc)
        if unb >= Fraction(2) ** 16384 and unm & 0x08:
            kind, scale = 'OE', Fraction(2) ** -BIAS
        elif e < EMIN and unm & 0x10:
            kind, scale = 'UE', Fraction(2) ** BIAS
        elif unb >= Fraction(2) ** 16384:
            kind, scale = 'OE-masked', None
        elif e < EMIN:
            kind, scale = 'UE-masked', None
        else:
            kind, scale = 'none', None
        if scale is None:
            continue
        Y = Exact(abs(x) * scale)
        mag = round_mag(Y, neg, p, None, rc)
        pred = enc80(-mag if neg else mag)
        inexact = mag != abs(x) * scale
        up = mag > abs(x) * scale
        key = (kind, pc)
        s = stats.setdefault(key, {'value': [0, 0], 'C1': [0, 0], 'PE': [0, 0]})
        okv = pred == (hse, hm)
        s['value'][0 if okv else 1] += 1
        s['C1'][0 if bool(sw & 0x200) == (inexact and up) else 1] += 1
        s['PE'][0 if bool(sw & 0x20) == inexact else 1] += 1
        if not okv and len(ex.setdefault(key, [])) < 4:
            ex[key].append('%s cw=%04x a=%s b=%s hw=%s pred=%s sw=%04x' % (d['op'], cw, d['a'], d['b'], hv, f80(*pred) if pred else 'off-grid', sw))
    out.append('== ' + title + ': unmasked OE/UE, register destination: value = round_p(exact * 2^-+24576), PE, C1 = inexact and rounded up in magnitude ==')
    for key in sorted(stats):
        s = stats[key]
        out.append('%s PC=%d value agree=%d disagree=%d | C1 agree=%d disagree=%d | PE agree=%d disagree=%d' % (
            key[0], key[1], s['value'][0], s['value'][1], s['C1'][0], s['C1'][1], s['PE'][0], s['PE'][1]))
        for e in ex.get(key, []):
            out.append('    e.g. ' + e)
    out.append('')


def analyze_c1_stores(rows, out):
    """C1 and the memory destination for the stores, by unmasked set."""
    recs = [kv(r) for r in rows]
    masked = {(d['case'], d['op'], d['a'], int(d['cw'], 16) & 0xf00): d for d in recs if int(d['cw'], 16) & 0x3f == 0x3f}
    tab = {}
    for d in recs:
        if not d['op'].startswith(('fst', 'fist')):
            continue
        cw = int(d['cw'], 16)
        sw = int(d['sw'], 16)
        m = masked[(d['case'], d['op'], d['a'], cw & 0xf00)]
        msw = int(m['sw'], 16)
        written = d['mem'] != orig_of(d)
        key = (d['op'], d['case'], unm_set(cw), flags(sw & 0x3f))
        c1 = sw >> 9 & 1
        t = tab.setdefault(key, {})
        k2 = ('written' if written else 'not-written', 'C1=%d' % c1, 'maskedC1=%d' % (msw >> 9 & 1))
        t[k2] = t.get(k2, 0) + 1
    out.append('== c1: stores, by unmasked set: memory written?, C1 (with the masked C1 of the same RC/PC) ==')
    for key in sorted(tab):
        out.append('%-9s %-12s unmasked=%-10s flags=%-10s ' % key + ' '.join('%s/%s/%s:%d' % (k + (v,)) for k, v in sorted(tab[key].items())))
    out.append('')

# ---------------------------------------------------------- cross-vendor

def crossdiff(d1, d2, out):
    out.append('== cross-vendor diff: %s vs %s ==' % (d1, d2))
    for name in ('pc', 'pcb', 'other', 'unmasked', 'c1'):
        p1, p2 = os.path.join(d1, name + '.txt'), os.path.join(d2, name + '.txt')
        if not (os.path.exists(p1) and os.path.exists(p2)):
            out.append('%s: missing' % name)
            continue
        _, r1 = read(p1)
        _, r2 = read(p2)
        n = 0
        ex = []
        if len(r1) != len(r2):
            out.append('%s: line counts differ %d %d' % (name, len(r1), len(r2)))
        for a, b in zip(r1, r2):
            # ignore fields that are machine-specific by construction
            fa = [t for t in a if not t.startswith(('code=',))]
            fb = [t for t in b if not t.startswith(('code=',))]
            if fa != fb:
                n += 1
                if len(ex) < 60:
                    diff = [(x, y) for x, y in zip(fa, fb) if x != y]
                    ex.append(' '.join(a[:5]) + ' :: ' + ' '.join('%s|%s' % xy for xy in diff))
        out.append('%s: %d lines, %d differ' % (name, len(r1), n))
        for e in ex:
            out.append('    ' + e)
    out.append('')


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(2)
    d = sys.argv[1]
    out = []
    cpu, pcrows = read(os.path.join(d, 'pc.txt'))
    out.extend(cpu[:2])
    out.append('')
    analyze_pc(pcrows, out)
    if os.path.exists(os.path.join(d, 'pcb.txt')):
        _, pcbrows = read(os.path.join(d, 'pcb.txt'))
        analyze_pc(pcbrows, out, 'pcb')
    _, orows = read(os.path.join(d, 'other.txt'))
    analyze_other(orows, out)
    _, urows = read(os.path.join(d, 'unmasked.txt'))
    analyze_unmasked(urows, out, 'unmasked')
    analyze_c1_bias(urows, out, 'unmasked')
    _, crows = read(os.path.join(d, 'c1.txt'))
    analyze_c1_bias(crows, out)
    analyze_c1_stores(crows, out)
    analyze_unmasked(crows, out, 'c1')
    if len(sys.argv) > 2:
        crossdiff(d, sys.argv[2], out)
    print('\n'.join(out))


if __name__ == '__main__':
    main()
