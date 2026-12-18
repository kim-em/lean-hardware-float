/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.F128Model

/-!
# binary128 known answers (block `f128-kat`)

Hand-derived outcomes of the binary128 operations, from
IEEE 754-2019 and the rules of the binary128 policy as `PLAN.md`
(*binary128*) and `AArch64Float/F128/Policy.lean` state them, never from
an oracle run.  They cover what the comparison with x86-64's `__float128`
cannot (`tests/ORACLES.md`): NaN payloads and the NaN selection of one,
two and three operands (the `fmal` quiet-NaN order `x, y, z` against the
signalling order `z, x, y`), the two default NaNs, tininess before
rounding, the NaN conversions, `saturateSign` on NaNs and out-of-range
values; and, for every rounding mode, ties, near-ties, overflow, the sign
of an exact zero and divide-by-zero.

Each case is checked against both models of `HardwareFloatTest.F128Model`
(the public API and the specification), with the fault of `--fault`
applied to each.  The derivations are in the comments; `0x30` is
underflow and inexact, `0x28` overflow and inexact.
-/

namespace HardwareFloatTest.F128.Kat

/-- A known answer: operation, rounding mode, operands (hexadecimal), result
and flags (oracle encoding). -/
structure KA where
  op : String
  rm : String
  a : Nat
  b : Nat := 0
  c : Nat := 0
  res : Nat
  flags : Nat
  what : String

def ONE : Nat := 0x3fff0000000000000000000000000000
def NONE : Nat := 0xbfff0000000000000000000000000000
def THREE : Nat := 0x40008000000000000000000000000000
def ZERO : Nat := 0
def NZERO : Nat := 0x80000000000000000000000000000000
def INF : Nat := 0x7fff0000000000000000000000000000
def NINF : Nat := 0xffff0000000000000000000000000000
def MAXF : Nat := 0x7ffeffffffffffffffffffffffffffff
def NMAXF : Nat := 0xfffeffffffffffffffffffffffffffff
/-- The default NaN of the soft-float routines and of `fmal`. -/
def DNAN : Nat := 0x7fffffffffffffffffffffffffffffff
/-- The A64 default NaN, that of `sqrtl`. -/
def A64NAN : Nat := 0x7fff8000000000000000000000000000
def qA : Nat := 0x7fff800000000000000000000000000a
def qB : Nat := 0x7fff800000000000000000000000000b
def qC : Nat := 0x7fff800000000000000000000000000c
def sA : Nat := 0x7fff000000000000000000000000000a
def sB : Nat := 0x7fff000000000000000000000000000b
def sC : Nat := 0x7fff000000000000000000000000000c
/-- A negative quiet NaN with payload `0xB · 2^100`, and its signalling form. -/
def qBn : Nat := 0xffff80b0000000000000000000000000
def sBn : Nat := 0xffff00b0000000000000000000000000
/-- `(1 + 2^-112) · 2^-8000` and `(2 - 2^-111) · 2^-8384`: their exact product
is `2^-16382 · (1 - 2^-224)`, tiny, and rounds to `2^-16382` to nearest and
up (also with an unbounded exponent, so only tininess *before* rounding
makes it underflow), to the largest subnormal down and toward zero. -/
def TA : Nat := 0x20bf0000000000000000000000000001
def TB : Nat := 0x1f40fffffffffffffffffffffffffffe
def MINN : Nat := 0x00010000000000000000000000000000
def MAXS : Nat := 0x0000ffffffffffffffffffffffffffff

def kats : List KA := [
  -- NaN selection, two operands: the first signalling NaN, else the first
  -- quiet NaN, quieted, sign and payload kept (subtraction does not flip it)
  { op := "add", rm := "rne", a := qA, b := ONE, res := qA, flags := 0, what := "qNaN + 1" },
  { op := "add", rm := "rne", a := ONE, b := sA, res := qA, flags := 1, what := "1 + sNaN quieted" },
  { op := "add", rm := "rne", a := qA, b := sBn, res := qBn, flags := 1, what := "sNaN before an earlier qNaN" },
  { op := "mul", rm := "rne", a := sA, b := qBn, res := qA, flags := 1, what := "first sNaN" },
  { op := "div", rm := "rne", a := qBn, b := qA, res := qBn, flags := 0, what := "first qNaN, negative" },
  { op := "sub", rm := "rne", a := qA, b := qBn, res := qA, flags := 0, what := "qNaN - qNaN" },
  { op := "sub", rm := "rne", a := ONE, b := sBn, res := qBn, flags := 1, what := "1 - sNaN keeps its sign" },
  -- one operand
  { op := "sqrt", rm := "rne", a := sBn, res := qBn, flags := 1, what := "sqrt sNaN" },
  { op := "sqrt", rm := "rne", a := NZERO, res := NZERO, flags := 0, what := "sqrt -0" },
  -- the default NaNs: all fraction bits set for + - * / and fmal, A64's for sqrtl
  { op := "add", rm := "rne", a := INF, b := NINF, res := DNAN, flags := 1, what := "inf - inf" },
  { op := "mul", rm := "rne", a := ZERO, b := INF, res := DNAN, flags := 1, what := "0 * inf" },
  { op := "div", rm := "rne", a := ZERO, b := ZERO, res := DNAN, flags := 1, what := "0 / 0" },
  { op := "div", rm := "rup", a := INF, b := INF, res := DNAN, flags := 1, what := "inf / inf" },
  { op := "sqrt", rm := "rne", a := NONE, res := A64NAN, flags := 1, what := "sqrt -1" },
  { op := "sqrt", rm := "rdn", a := NINF, res := A64NAN, flags := 1, what := "sqrt -inf" },
  -- fmal(x, y, z): quiet NaNs in the order x, y, z; signalling in z, x, y
  { op := "fma", rm := "rne", a := qA, b := qB, c := qC, res := qA, flags := 0, what := "fma qNaN order x" },
  { op := "fma", rm := "rne", a := ONE, b := qB, c := qC, res := qB, flags := 0, what := "fma qNaN order y" },
  { op := "fma", rm := "rne", a := ONE, b := ONE, c := qC, res := qC, flags := 0, what := "fma qNaN z" },
  { op := "fma", rm := "rne", a := qA, b := sB, c := qC, res := qB, flags := 1, what := "fma sNaN y over qNaNs" },
  { op := "fma", rm := "rne", a := sA, b := sB, c := sC, res := qC, flags := 1, what := "fma sNaN order z first" },
  { op := "fma", rm := "rne", a := sA, b := ONE, c := qC, res := qA, flags := 1, what := "fma sNaN x over qNaN z" },
  { op := "fma", rm := "rne", a := ZERO, b := INF, c := qC, res := DNAN, flags := 1, what := "0 * inf + qNaN" },
  { op := "fma", rm := "rne", a := ZERO, b := INF, c := sC, res := qC, flags := 1, what := "0 * inf + sNaN" },
  { op := "fma", rm := "rne", a := INF, b := ZERO, c := ONE, res := DNAN, flags := 1, what := "inf * 0 + 1" },
  { op := "fma", rm := "rne", a := qA, b := ZERO, c := INF, res := qA, flags := 0, what := "qNaN * 0 + inf" },
  -- tininess before rounding; an exact tiny result raises nothing
  { op := "mul", rm := "rne", a := TA, b := TB, res := MINN, flags := 0x30, what := "tiny before rounding, nearest" },
  { op := "mul", rm := "rup", a := TA, b := TB, res := MINN, flags := 0x30, what := "tiny before rounding, up" },
  { op := "mul", rm := "rdn", a := TA, b := TB, res := MAXS, flags := 0x30, what := "tiny, down" },
  { op := "mul", rm := "rtz", a := TA, b := TB, res := MAXS, flags := 0x30, what := "tiny, toward zero" },
  { op := "fma", rm := "rne", a := TA, b := TB, c := ZERO, res := MINN, flags := 0x30, what := "fma tiny before rounding" },
  { op := "mul", rm := "rne", a := MINN, b := 0x3ffe0000000000000000000000000000,
    res := 0x00008000000000000000000000000000, flags := 0, what := "exact tiny 2^-16383" },
  -- 2^-1022 · (1 - 2^-113) to binary64: rounds to 2^-1022, tiny before rounding
  { op := "tof64", rm := "rne", a := 0x3c00ffffffffffffffffffffffffffff, res := 0x0010000000000000,
    flags := 0x30, what := "tof64 tiny before rounding" },
  -- NaN conversions (FPConvertNaN): sign kept, fraction shifted, quiet bit set
  { op := "tof64", rm := "rne", a := qA, res := 0x7ff8000000000000, flags := 0, what := "tof64 low payload dropped" },
  -- fraction 0x0123456789abcdef000000000000: its top 52 bits are 0x0123456789abc
  { op := "tof64", rm := "rne", a := 0x7fff0123456789abcdef000000000000, res := 0x7ff8123456789abc,
    flags := 1, what := "tof64 sNaN payload" },
  -- fraction 0x80b00…: top 23 bits 0x405800, top 10 bits 0x202
  { op := "tof32", rm := "rne", a := qBn, res := 0xffc05800, flags := 0, what := "tof32 qNaN payload" },
  { op := "tof16", rm := "rne", a := qBn, res := 0xfe02, flags := 0, what := "tof16 qNaN payload" },
  -- payload 1 shifted up by 112 - 52 = 60 bits, by 112 - 23 = 89 bits
  { op := "fromf64", rm := "rne", a := 0xfff0000000000001, res := 0xffff8000000000001000000000000000,
    flags := 1, what := "fromf64 sNaN" },
  { op := "fromf32", rm := "rne", a := 0xff800001, res := 0xffff8000020000000000000000000000,
    flags := 1, what := "fromf32 sNaN" },
  -- C's truncating conversions: saturateSign (NaNs by their sign), invalid alone
  { op := "toi32", rm := "rne", a := qA, res := 0x7fffffff, flags := 1, what := "(int32_t) +qNaN" },
  { op := "toi32", rm := "rne", a := qBn, res := 0x80000000, flags := 1, what := "(int32_t) -qNaN" },
  { op := "tou32", rm := "rne", a := qA, res := 0xffffffff, flags := 1, what := "(uint32_t) +qNaN" },
  { op := "tou32", rm := "rne", a := qBn, res := 0, flags := 1, what := "(uint32_t) -qNaN" },
  { op := "toi64", rm := "rne", a := sBn, res := 0x8000000000000000, flags := 1, what := "(int64_t) -sNaN" },
  { op := "tou128", rm := "rne", a := INF, res := 0xffffffffffffffffffffffffffffffff, flags := 1,
    what := "(unsigned __int128) inf" },
  { op := "toi128", rm := "rne", a := NINF, res := 0x80000000000000000000000000000000, flags := 1,
    what := "(__int128) -inf" },
  { op := "toi32", rm := "rne", a := 0x401e0000000000000000000000000000, res := 0x7fffffff, flags := 1,
    what := "(int32_t) 2^31" },
  -- -(2^31 + 1/2) truncates to -2^31, in range: inexact only
  { op := "toi32", rm := "rne", a := 0xc01e0000000100000000000000000000, res := 0x80000000, flags := 0x20,
    what := "(int32_t) -(2^31 + 1/2)" },
  { op := "tou32", rm := "rne", a := 0xbffe0000000000000000000000000000, res := 0, flags := 0x20,
    what := "(uint32_t) -1/2" },
  { op := "tou32", rm := "rne", a := NONE, res := 0, flags := 1, what := "(uint32_t) -1" },
  -- 1/3 = 2^-2 · (1 + 1/3): fraction 0x5555…5 and a remainder of a third of an ulp
  { op := "div", rm := "rne", a := ONE, b := THREE, res := 0x3ffd5555555555555555555555555555, flags := 0x20, what := "1/3 nearest" },
  { op := "div", rm := "rdn", a := ONE, b := THREE, res := 0x3ffd5555555555555555555555555555, flags := 0x20, what := "1/3 down" },
  { op := "div", rm := "rtz", a := ONE, b := THREE, res := 0x3ffd5555555555555555555555555555, flags := 0x20, what := "1/3 toward zero" },
  { op := "div", rm := "rup", a := ONE, b := THREE, res := 0x3ffd5555555555555555555555555556, flags := 0x20, what := "1/3 up" },
  { op := "div", rm := "rne", a := NONE, b := THREE, res := 0xbffd5555555555555555555555555555, flags := 0x20, what := "-1/3 nearest" },
  { op := "div", rm := "rdn", a := NONE, b := THREE, res := 0xbffd5555555555555555555555555556, flags := 0x20, what := "-1/3 down" },
  { op := "div", rm := "rup", a := NONE, b := THREE, res := 0xbffd5555555555555555555555555555, flags := 0x20, what := "-1/3 up" },
  { op := "div", rm := "rtz", a := NONE, b := THREE, res := 0xbffd5555555555555555555555555555, flags := 0x20, what := "-1/3 toward zero" },
  -- 1 + 2^-113, a tie: even (1) to nearest
  { op := "add", rm := "rne", a := ONE, b := 0x3f8e0000000000000000000000000000, res := ONE, flags := 0x20, what := "1 + half ulp nearest" },
  { op := "add", rm := "rdn", a := ONE, b := 0x3f8e0000000000000000000000000000, res := ONE, flags := 0x20, what := "1 + half ulp down" },
  { op := "add", rm := "rtz", a := ONE, b := 0x3f8e0000000000000000000000000000, res := ONE, flags := 0x20, what := "1 + half ulp toward zero" },
  { op := "add", rm := "rup", a := ONE, b := 0x3f8e0000000000000000000000000000, res := ONE + 1, flags := 0x20, what := "1 + half ulp up" },
  { op := "add", rm := "rne", a := ONE, b := 0x3f8e8000000000000000000000000000, res := ONE + 1, flags := 0x20, what := "1 + 3/4 ulp" },
  { op := "add", rm := "rne", a := ONE + 1, b := 0x3f8e0000000000000000000000000000, res := ONE + 2, flags := 0x20, what := "tie to even, up" },
  { op := "add", rm := "rne", a := MAXF, b := MAXF, res := INF, flags := 0x28, what := "overflow nearest" },
  { op := "add", rm := "rup", a := MAXF, b := MAXF, res := INF, flags := 0x28, what := "overflow up" },
  { op := "add", rm := "rdn", a := MAXF, b := MAXF, res := MAXF, flags := 0x28, what := "overflow down" },
  { op := "add", rm := "rtz", a := MAXF, b := MAXF, res := MAXF, flags := 0x28, what := "overflow toward zero" },
  { op := "add", rm := "rdn", a := NMAXF, b := NMAXF, res := NINF, flags := 0x28, what := "negative overflow down" },
  { op := "add", rm := "rup", a := NMAXF, b := NMAXF, res := NMAXF, flags := 0x28, what := "negative overflow up" },
  { op := "sub", rm := "rne", a := ONE, b := ONE, res := ZERO, flags := 0, what := "1 - 1 nearest" },
  { op := "sub", rm := "rdn", a := ONE, b := ONE, res := NZERO, flags := 0, what := "1 - 1 down is -0" },
  { op := "div", rm := "rne", a := NONE, b := ZERO, res := NINF, flags := 4, what := "-1 / 0" },
  -- (1 + 2^-112)^2 - 1 = 2^-111 · (1 + 2^-113), rounded once: a tie
  { op := "fma", rm := "rne", a := ONE + 1, b := ONE + 1, c := NONE,
    res := 0x3f900000000000000000000000000000, flags := 0x20, what := "fma single rounding, tie" },
  { op := "fma", rm := "rup", a := ONE + 1, b := ONE + 1, c := NONE,
    res := 0x3f900000000000000000000000000001, flags := 0x20, what := "fma single rounding, up" },
  { op := "sqrt", rm := "rne", a := 0x40010000000000000000000000000000, res := 0x40000000000000000000000000000000,
    flags := 0, what := "sqrt 4" },
  { op := "sqrt", rm := "rne", a := 1, res := 0x1fc80000000000000000000000000000, flags := 0,
    what := "sqrt 2^-16494 = 2^-8247" },
  -- comparisons: invalid for a signalling NaN (quiet) or any NaN (signalling)
  { op := "lt", rm := "rne", a := qA, b := ONE, res := 0, flags := 1, what := "qNaN < 1" },
  { op := "eq", rm := "rne", a := qA, b := ONE, res := 0, flags := 0, what := "qNaN == 1" },
  { op := "eq", rm := "rne", a := sA, b := ONE, res := 0, flags := 1, what := "sNaN == 1" },
  { op := "eq", rm := "rne", a := ZERO, b := NZERO, res := 1, flags := 0, what := "+0 == -0" },
  { op := "unord", rm := "rne", a := qA, b := qA, res := 1, flags := 0, what := "isunordered" },
  { op := "le", rm := "rne", a := NZERO, b := ZERO, res := 1, flags := 0, what := "-0 <= +0" },
  { op := "ne", rm := "rne", a := qA, b := qA, res := 1, flags := 0, what := "qNaN != qNaN" },
  { op := "isless", rm := "rne", a := qA, b := ONE, res := 0, flags := 0, what := "isless quiet" },
  { op := "gt", rm := "rne", a := INF, b := MAXF, res := 1, flags := 0, what := "inf > max" },
  { op := "ge", rm := "rne", a := ONE, b := THREE, res := 0, flags := 0, what := "1 >= 3" },
  -- integers to binary128
  { op := "fromu128", rm := "rne", a := 2 ^ 128 - 1, res := 0x407f0000000000000000000000000000, flags := 0x20,
    what := "2^128 - 1 nearest" },
  { op := "fromu128", rm := "rdn", a := 2 ^ 128 - 1, res := 0x407effffffffffffffffffffffffffff, flags := 0x20,
    what := "2^128 - 1 down" },
  { op := "fromi128", rm := "rne", a := 2 ^ 127, res := 0xc07e0000000000000000000000000000, flags := 0,
    what := "-2^127" },
  { op := "fromi64", rm := "rne", a := 2 ^ 64 - 1, res := NONE, flags := 0, what := "(int64_t) -1" },
  -- 2^64 - 1: exponent 63, fraction 63 ones then 49 zeros
  { op := "fromu64", rm := "rne", a := 2 ^ 64 - 1, res := 0x403efffffffffffffffe000000000000, flags := 0,
    what := "2^64 - 1" },
  { op := "fromi32", rm := "rup", a := 0x80000000, res := 0xc01e0000000000000000000000000000, flags := 0,
    what := "-2^31" },
  { op := "fromu32", rm := "rne", a := 0, res := ZERO, flags := 0, what := "unsigned 0 is +0" },
  { op := "fromf16", rm := "rne", a := 1, res := 0x3fe70000000000000000000000000000, flags := 0,
    what := "binary16 2^-24" } ]

/-- Check every known answer against both models, with the fault applied. -/
def check (fault : Fault := .none) (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut bad := 0
  let mut n := 0
  for k in kats do
    for m in [Model.api, Model.spec] do
      n := n + 1
      match Op.byName? k.op with
      | none => IO.println s!"FAIL f128 kat {k.what}: unknown op {k.op}"; bad := bad + 1
      | some op =>
        let want : Out := ⟨k.res, k.flags⟩
        match evalFault m fault op k.rm 0 k.a k.b k.c with
        | none => IO.println s!"FAIL f128 kat {k.what}: {m.name} does not cover {k.op}"; bad := bad + 1
        | some got =>
          if got != want then
            bad := bad + 1
            if bad ≤ 10 then
              IO.println s!"FAIL f128 kat {k.what}: {k.op} {k.rm} a={toHex k.a 32} b={toHex k.b 32} \
                c={toHex k.c 32}: expected {want.render op.dst}, {m.name} gives {got.render op.dst}"
  if !quiet || bad != 0 then
    IO.println s!"  binary128 known answers: {n} checked ({kats.length} cases, api and spec), {bad} failures"
  return (n, bad)

/-! A few of the known answers as elaboration-time checks. -/

#guard (evalApi "add" (envOf "rne" 0) ONE 0x3f8e0000000000000000000000000000 0) == some ⟨ONE, 0x20⟩
#guard (evalApi "fma" (envOf "rne" 0) qA qB qC) == some ⟨qA, 0⟩
#guard (evalApi "toi32" (envOf "rne" 0) qBn 0 0) == some ⟨0x80000000, 1⟩
#guard (evalApi "sqrt" (envOf "rne" 0) NONE 0 0) == some ⟨A64NAN, 1⟩

end HardwareFloatTest.F128.Kat
