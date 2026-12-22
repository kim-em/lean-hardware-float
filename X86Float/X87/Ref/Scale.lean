/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Scale

open IEEEFloat

@[expose] public section

/-!
# The x87 reference implementation: `fscale`, `fxtract`, `fprem`, `fprem1`

The case splits of the specification (`fscaleCase`, `fxtractCase`,
`premCase`) with every finite branch computed in exact integer arithmetic
and rounded by the generic reference rounding (`roundBitsP` under
`x87Policy`, `IEEEFloat/Ref/Generic.lean`): `refK` rounds `±n · 2^k`.
`fscale` truncates `ST(1)` with `Ref.truncate` and no clamp; `fprem` and
`fprem1` use the remainder kernel `Fast.remCore`.  Each is proved equal to
the specification (`fscale_eq_spec`, `fxtract_eq_spec`, `fpremN_eq_spec`,
`fprem1N_eq_spec`), and the fast forms equal to it
(`Fast.fscaleF_eq_ref` and the rest).
-/

namespace X86Float
namespace X87
namespace Ref

open IEEEFloat.Ref IEEEFloat.Fast X86Float.X87.Fast

/-- The rounding of `(-1)^neg · n · 2^k` in `rm` by the generic reference,
a zero of sign `zs` when `n = 0`, with `C1`. -/
def refK (rm : RoundingMode) (neg zs : Bool) (n : Nat) (k : Int) : F80 × Status :=
  if n = 0 then (ofCanon (encode (Value.zero zs)), {})
  else
    let R := roundBitsP x87Policy fmt rm neg n 1 k
    (ofCanon R.1,
      { flags := R.2, c1 := roundedUp (Value.signRat neg * n * 2 ^ k) (decode R.1) R.2 })

theorem refK_eq_finK (rm : RoundingMode) (neg zs : Bool) (n : Nat) (k : Int) (hn : n < 2 ^ 128) :
    refK rm neg zs n k = finK rm neg zs n k := by
  rw [finK_eq _ _ _ _ _ hn]
  unfold refK Policy.finite
  by_cases h0 : n = 0
  · subst h0
    have h : Value.signRat neg * ((0 : Nat) : Rat) * 2 ^ k = 0 := by simp
    rw [ite_eq_left rfl, h, ite_eq_left rfl]
    rfl
  have hq : Value.signRat neg * (n : Rat) * 2 ^ k ≠ 0 := by
    have : (n : Rat) ≠ 0 := by simp [h0]
    have : (2 : Rat) ^ k ≠ 0 := RatPow.two_zpow_ne_zero k
    cases neg <;> simp [Value.signRat] <;> grind
  rw [ite_eq_right h0, ite_eq_right hq, roundBitsP_eq (hd := by decide), signRat_div_one]

/-- `fscale`: the significand of `ST(0)` at exponent `qexp + trunc(ST(1))`. -/
def fscale (rm : RoundingMode) (x y : F80) : F80 × Status :=
  fscaleCase (fun rm a b => refK rm (decode a).sign (decode a).sign (decode a).sig
    ((decode a).qexp + Ref.truncate fmt (decode b))) rm x y

theorem fscale_eq_fast (rm : RoundingMode) (x y : F80) : fscale rm x y = Fast.fscaleF rm x y := by
  rw [Fast.fscaleF_eq_spec]
  unfold fscale X87.fscale
  congr 1
  funext rm a b
  rw [refK_eq_finK _ _ _ _ _ (Nat.lt_trans (sig_lt a) (by decide)), truncate_eq_spec]
  unfold fscaleFin
  rw [fscaleFinWith_eq]
  rfl

theorem fscale_eq_spec (rm : RoundingMode) (x y : F80) : fscale rm x y = X87.fscale rm x y := by
  rw [fscale_eq_fast, Fast.fscaleF_eq_spec]

/-- `fxtract`: the significand at exponent `-log₂ sig` and the exponent. -/
def fxtract (x : F80) : (F80 × F80) × Status :=
  fxtractCase (fun a =>
    let v := decode a
    let L := Nat.log2 v.sig
    let e : Int := (L : Int) + v.qexp
    let s := refK .nearestEven v.sign v.sign v.sig (-(L : Int))
    let x := refK .nearestEven (decide (e < 0)) false e.natAbs 0
    ((s.1, x.1), { flags := s.2.flags ||| x.2.flags })) x

theorem fxtract_eq_fast (x : F80) : fxtract x = Fast.fxtractF x := by
  unfold fxtract Fast.fxtractF
  congr 1
  funext a
  have hL := log2_sig_lt a
  have hq := qexp_bounds a
  unfold fxtractFinF
  simp only []
  rw [refK_eq_finK _ _ _ _ _ (Nat.lt_trans (sig_lt a) (by decide)), refK_eq_finK _ _ _ _ _ (by lia)]

theorem fxtract_eq_spec (x : F80) : fxtract x = X87.fxtract x := by
  rw [fxtract_eq_fast, Fast.fxtractF_eq_spec]

/-- The finite nonzero branch of `fprem`/`fprem1` (`premFinF` with the
reference rounding). -/
def premFin (nOf : PartialN) (nearest : Bool) (a b : Bits fmt) : F80 × RemCodes :=
  let va := decode a
  let vb := decode b
  let D := expOf va - expOf vb
  if D < 64 then
    let c := remCore nearest va.sig va.qexp vb.sig vb.qexp
    let r := refK .nearestEven (va.sign != c.2.2.1) va.sign c.2.1 c.2.2.2
    let st : Status := { flags := r.2.flags, c1 := c.1 % 2 == 1 }
    (r.1, { status := st, c2 := false, c3c0 := some (c.1 / 2 % 2 == 1, c.1 / 4 % 2 == 1) })
  else
    let c := remCore false va.sig va.qexp vb.sig (vb.qexp + (D - nOf D))
    let r := refK .nearestEven (va.sign != c.2.2.1) va.sign c.2.1 c.2.2.2
    (r.1, { status := { flags := r.2.flags }, c2 := true, c3c0 := some (false, false) })

theorem premFin_eq_fast (nOf : PartialN) (nearest : Bool) (a b : Bits fmt) (hb : 0 < (decode b).sig) :
    premFin nOf nearest a b = premFinF nOf nearest a b := by
  have hsa := sig_lt a
  have hsb := sig_lt b
  unfold premFin premFinF
  simp only []
  split
  · rw [refK_eq_finK _ _ _ _ _ (Nat.lt_trans (remCore_lt _ _ _ _ _ hsa hb hsb) (by decide))]
  · rw [refK_eq_finK _ _ _ _ _ (Nat.lt_trans (remCore_lt _ _ _ _ _ hsa hb hsb) (by decide))]

/-- `fprem` with the partial-reduction choice `nOf`. -/
def fpremN (nOf : PartialN) (x y : F80) : F80 × RemCodes := premCase (premFin nOf false) x y

/-- `fprem1` with the partial-reduction choice `nOf`. -/
def fprem1N (nOf : PartialN) (x y : F80) : F80 × RemCodes := premCase (premFin nOf true) x y

theorem fpremN_eq_fast (nOf : PartialN) (x y : F80) : fpremN nOf x y = Fast.fpremNF nOf x y :=
  premCase_congr _ _ (fun a b hb => premFin_eq_fast nOf false a b hb) x y

theorem fprem1N_eq_fast (nOf : PartialN) (x y : F80) : fprem1N nOf x y = Fast.fprem1NF nOf x y :=
  premCase_congr _ _ (fun a b hb => premFin_eq_fast nOf true a b hb) x y

theorem fpremN_eq_spec (nOf : PartialN) (x y : F80) : fpremN nOf x y = X87.fpremN nOf x y := by
  rw [fpremN_eq_fast, Fast.fpremNF_eq_spec]

theorem fprem1N_eq_spec (nOf : PartialN) (x y : F80) : fprem1N nOf x y = X87.fprem1N nOf x y := by
  rw [fprem1N_eq_fast, Fast.fprem1NF_eq_spec]

end Ref

namespace Fast

theorem fscaleF_eq_ref (rm : RoundingMode) (x y : F80) : fscaleF rm x y = Ref.fscale rm x y :=
  (Ref.fscale_eq_fast rm x y).symm

theorem fxtractF_eq_ref (x : F80) : fxtractF x = Ref.fxtract x := (Ref.fxtract_eq_fast x).symm

theorem fpremNF_eq_ref (nOf : PartialN) (x y : F80) : fpremNF nOf x y = Ref.fpremN nOf x y :=
  (Ref.fpremN_eq_fast nOf x y).symm

theorem fprem1NF_eq_ref (nOf : PartialN) (x y : F80) : fprem1NF nOf x y = Ref.fprem1N nOf x y :=
  (Ref.fprem1N_eq_fast nOf x y).symm

end Fast

end X87
end X86Float
