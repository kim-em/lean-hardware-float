/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Spec.Arith

open IEEEFloat

@[expose] public section

/-!
# x87 extended: `fscale`, `fxtract`, `fprem` and `fprem1`

The definitions, written over the specification, without their `@[csimp]`
hooks.  Import `X86Float.X87.Scale` (or `X86Float`), which adds them.

The four instructions on register operands, with every exception masked,
at precision control extended, following the Intel SDM Vol. 2 pages
`FSCALE`, `FXTRACT`, `FPREM` and `FPREM1` (their Operation sections and
Tables 3-33, 3-34 and 3-36, whose rows are `ST(0)` and columns `ST(1)`),
and Vol. 1 §4.8.3.5, §4.9 and chapter 8 for the operand and NaN rules.
The rules the SDM leaves open were settled on an AMD EPYC 9R14 and an
Intel Xeon 8488C (`tests/hw/x87`, docs/SPEC.md §31).

* **Operands** are read as for the arithmetic (`reg`): an unsupported
  register gives the QNaN floating-point indefinite with invalid, a
  pseudo-denormal is read as the normal of biased exponent 1 and raises
  the denormal-operand flag.  A NaN operand gives the x87 NaN rule
  (`propagate`).  A subnormal or marked operand raises the
  denormal-operand flag unless an operand is a NaN or the operation is
  invalid (`markDE`).
* **The exponent** of a finite nonzero value is `⌊log₂ |v|⌋` (`expOf`),
  also for a denormal: `fxtract` returns it, and the exponent difference of
  `fprem`/`fprem1` is taken between these (observed: a denormal divisor
  counts with its normalised exponent).
* **`fscale`** (`ST(0) · 2^trunc(ST(1))`) rounds in the rounding control.
  `C1` is set when the result was rounded up in magnitude.  The fast
  implementation clamps the scale to `±2^16` (`clampScale`), so that a huge
  `ST(1)` is never expanded to an integer; `Fast.fscaleFin_clamp` proves
  that the clamp does not change the result.
* **`fxtract`** returns the significand (the new `ST(0)`, the value with
  exponent 0 and the operand's sign) and the exponent (the new `ST(1)`), in
  that order.  A zero gives itself and `−∞` with divide-by-zero, an
  infinity gives itself and `+∞`, a NaN gives the quieted NaN twice.
* **`fprem` and `fprem1`** give the remainder, which is exact, and the
  condition codes (`RemCodes`).  If the exponent difference `D` is below
  64 the quotient `Q` of the magnitudes is truncated (`fprem`) or rounded
  to nearest even (`fprem1`), `C2 = 0` and `C0 C3 C1` are bits 2, 1, 0 of
  `Q`.  Otherwise the reduction is partial: the dividend is reduced by the
  truncated multiple of `ST(1) · 2^(D − N)`, with `N` between 32 and 63
  chosen by the implementation (a parameter, `PartialN`; on the AMD test
  machine `N = 32 + D mod 32`, `amdPartialN`), `C2 = 1` and `C0 C3 C1` are
  cleared.  A NaN result (a NaN operand, an invalid operation) clears `C1`
  and `C2` and leaves `C0` and `C3` unchanged (`c3c0 = none`), as the test
  machine does; the SDM gives no rule for that case.
* **`C0`, `C2` and `C3`** are undefined after `fscale` and `fxtract`; the
  test machine leaves them unchanged, and the specification does not
  return them.  Both clear `C1` unless `fscale` rounded up.
-/

namespace X86Float
namespace X87

/-- `⌊log₂ |v|⌋` of a finite nonzero value, from its integer fields:
`log₂ sig + qexp`. -/
def expOf (v : Value fmt) : Int := (Nat.log2 v.sig : Int) + v.qexp

/-- The magnitude `|v|` of a finite value. -/
def magRat (v : Value fmt) : Rat := (v.sig : Rat) * 2 ^ v.qexp

/-! ## `fscale` -/

/-- The bound of the scale: every finite nonzero value scaled by `2^n`
with `|n| ≥ 2^16` overflows or rounds as a value below half the smallest
denormal. -/
def scaleBound : Int := 2 ^ 16

/-- The scale `n` clamped to `[-2^16, 2^16]`. -/
def clampScale (n : Int) : Int := max (-scaleBound) (min scaleBound n)

/-- The finite branch of `fscale`, with the scale `sc` applied to
`trunc(ST(1))`: the rounding of `ST(0) · 2^sc(trunc ST(1))`, with `C1`. -/
def fscaleFinWith (sc : Int → Int) (rm : RoundingMode) (a b : Bits fmt) : F80 × Status :=
  let q := (decode a).rat * 2 ^ sc (Spec.truncate fmt (decode b))
  let r := x87Policy.finite fmt rm q (decode a).sign
  (ofCanon r.1, { flags := r.2, c1 := roundedUp q (decode r.1) r.2 })

/-- The finite branch of `fscale`. -/
def fscaleFin (rm : RoundingMode) (a b : Bits fmt) : F80 × Status := fscaleFinWith id rm a b

/-- The case split of `fscale` on its operands (Table 3-36), with the
finite branch `fin`. -/
def fscaleCase (fin : RoundingMode → Bits fmt → Bits fmt → F80 × Status) (rm : RoundingMode)
    (x y : F80) : F80 × Status :=
  match reg x, reg y with
  | some (a, da), some (b, db) =>
    match propagate [a, b] with
    | some r => (ofCanon r.1, { flags := r.2 })
    | none =>
      let va := decode a
      let vb := decode b
      let dn : Flags := markDE (da || db) [a, b] { denormal := a.isSubnormal || b.isSubnormal }
      if va.isInf && vb.isInf && vb.sign then unsupportedResult
      else if va.isZero && vb.isInf && !vb.sign then unsupportedResult
      else if va.isInf then (ofCanon (encode (Value.inf va.sign)), { flags := dn })
      else if vb.isInf then
        (ofCanon (encode (if vb.sign then Value.zero va.sign else Value.inf va.sign)), { flags := dn })
      else
        let r := fin rm a b
        (r.1, { r.2 with flags := r.2.flags ||| dn })
  | _, _ => unsupportedResult

/-- `fscale` in rounding mode `rm`: `x` is `ST(0)`, `y` is `ST(1)`; the
result replaces `ST(0)`. -/
def fscale (rm : RoundingMode) (x y : F80) : F80 × Status := fscaleCase fscaleFin rm x y

/-! ## `fxtract` -/

/-- The finite nonzero branch of `fxtract`: the significand `v / 2^e` with
the sign of `v`, and the exponent `e`, both exact. -/
def fxtractFin (a : Bits fmt) : (F80 × F80) × Status :=
  let v := decode a
  let e := expOf v
  let s := x87Policy.finite fmt .nearestEven (v.rat / 2 ^ e) v.sign
  let x := x87Policy.finite fmt .nearestEven (e : Rat) false
  ((ofCanon s.1, ofCanon x.1), { flags := s.2 ||| x.2 })

/-- The case split of `fxtract`, with the finite branch `fin`. -/
def fxtractCase (fin : Bits fmt → (F80 × F80) × Status) (x : F80) : (F80 × F80) × Status :=
  match reg x with
  | none => ((indefinite, indefinite), { flags := { invalid := true } })
  | some (a, d) =>
    match propagate [a] with
    | some r => ((ofCanon r.1, ofCanon r.1), { flags := r.2 })
    | none =>
      let v := decode a
      if v.isInf then ((ofCanon a, ofCanon (encode (Value.inf false))), {})
      else if v.isZero then
        ((ofCanon a, ofCanon (encode (Value.inf true))), { flags := { divByZero := true } })
      else
        let r := fin a
        (r.1, { r.2 with flags := r.2.flags ||| markDE d [a] { denormal := a.isSubnormal } })

/-- `fxtract`: the significand (the new `ST(0)`) and the exponent (the new
`ST(1)`). -/
def fxtract (x : F80) : (F80 × F80) × Status := fxtractCase fxtractFin x

/-! ## `fprem` and `fprem1` -/

/-- The condition codes of `fprem`/`fprem1`, with the flags. -/
structure RemCodes where
  /-- The flags, and `C1` (bit 0 of the quotient). -/
  status : Status := {}
  /-- `C2`: the reduction is partial. -/
  c2 : Bool := false
  /-- `C3` and `C0` (bits 1 and 2 of the quotient), or `none` when they are
  left unchanged. -/
  c3c0 : Option (Bool × Bool) := none
deriving DecidableEq, Repr, Inhabited

/-- The implementation's choice of `N` (from 32 to 63) for an exponent
difference `D ≥ 64`. -/
abbrev PartialN := Int → Nat

/-- A choice of `N` the SDM allows. -/
def PartialN.Valid (n : PartialN) : Prop := ∀ D, 64 ≤ D → 32 ≤ n D ∧ n D ≤ 63

/-- `N` on the AMD test machine: `32 + D mod 32`, so that the exponent
difference left is a multiple of 32. -/
def amdPartialN : PartialN := fun D => 32 + (D % 32).toNat

theorem amdPartialN_valid : amdPartialN.Valid := by
  intro D _
  unfold amdPartialN
  have := Int.emod_nonneg D (show (32 : Int) ≠ 0 by decide)
  have := Int.emod_lt_of_pos D (show (0 : Int) < 32 by decide)
  lia

/-- The finite nonzero branch of `fprem` (`nearest = false`) and `fprem1`
(`nearest = true`). -/
def premFin (nOf : PartialN) (nearest : Bool) (a b : Bits fmt) : F80 × RemCodes :=
  let va := decode a
  let vb := decode b
  let A := magRat va
  let B := magRat vb
  let D := expOf va - expOf vb
  if D < 64 then
    let Q := roundToInt (if nearest then .nearestEven else .towardZero) false (A / B)
    let r := x87Policy.finite fmt .nearestEven (Value.signRat va.sign * (A - Q * B)) va.sign
    let st : Status := { flags := r.2, c1 := Q % 2 == 1 }
    (ofCanon r.1, { status := st, c2 := false, c3c0 := some (Q / 2 % 2 == 1, Q / 4 % 2 == 1) })
  else
    let S : Rat := 2 ^ (D - nOf D)
    let Q := roundToInt .towardZero false (A / B / S)
    let r := x87Policy.finite fmt .nearestEven (Value.signRat va.sign * (A - Q * B * S)) va.sign
    (ofCanon r.1, { status := { flags := r.2 }, c2 := true, c3c0 := some (false, false) })

/-- The result of an invalid `fprem`/`fprem1`. -/
def premInvalid : F80 × RemCodes := (indefinite, { status := { flags := { invalid := true } } })

/-- The case split of `fprem`/`fprem1` (Tables 3-33 and 3-34) on the
operands, with the finite branch `fin`. -/
def premOp (fin : Bits fmt → Bits fmt → F80 × RemCodes) (x y : Operand) : F80 × RemCodes :=
  match x, y with
  | some (a, da), some (b, db) =>
    match propagate [a, b] with
    | some r => (ofCanon r.1, { status := { flags := r.2 } })
    | none =>
      let va := decode a
      let vb := decode b
      if va.isInf || vb.isZero then premInvalid
      else
        let dn := markDE (da || db) [a, b] { denormal := a.isSubnormal || b.isSubnormal }
        if vb.isInf || va.isZero then
          (ofCanon a, { status := { flags := dn }, c3c0 := some (false, false) })
        else
          let r := fin a b
          (r.1, { r.2 with status := { r.2.status with flags := r.2.status.flags ||| dn } })
  | _, _ => premInvalid

/-- The case split of `fprem`/`fprem1` on two registers. -/
def premCase (fin : Bits fmt → Bits fmt → F80 × RemCodes) (x y : F80) : F80 × RemCodes :=
  premOp fin (reg x) (reg y)

/-- `fprem` with the partial-reduction choice `nOf`: `x` is `ST(0)` (the
dividend), `y` is `ST(1)` (the modulus); the remainder replaces `ST(0)`. -/
def fpremN (nOf : PartialN) (x y : F80) : F80 × RemCodes := premCase (premFin nOf false) x y

/-- `fprem1` with the partial-reduction choice `nOf`. -/
def fprem1N (nOf : PartialN) (x y : F80) : F80 × RemCodes := premCase (premFin nOf true) x y

/-- `fprem` as on the AMD test machine. -/
def fprem (x y : F80) : F80 × RemCodes := fpremN amdPartialN x y

/-- `fprem1` as on the AMD test machine. -/
def fprem1 (x y : F80) : F80 × RemCodes := fprem1N amdPartialN x y

end X87
end X86Float
