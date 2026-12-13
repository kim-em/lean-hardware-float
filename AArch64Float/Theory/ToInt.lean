/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Theory.Unpack
public import IEEEFloat.Theory.ToInt

@[expose] public section

/-!
# A64 saturating float to integer

`Spec.toFixed f env rm signed w` (`FPToFixed` with zero fraction bits; the ten
`fcvt*` forms fix `rm` and `signed`) against the specification form
`IEEEFloat.Spec.toIntRound? f rm lo hi` on the *unpacked* operand
(`unpacked env a`; with input flushing off that is `a` itself):

* `toFixed_of_some`: when the specification form is `some t`, the result is
  `BitVec.ofInt w t`, inexact iff `t` differs from the value, and `IDC` for a
  flushed operand (`FZ`, not half), nothing else;
* `toFixed_of_none`: otherwise a NaN gives 0 and any other input (an
  infinity, or a finite value whose rounded integer is out of range) the
  bound on the side of its sign, with invalid and no inexact;
  `toFixed_of_lt_lo` and `toFixed_of_hi_lt` state the side in terms of the
  rounded integer;
* `toFixed_invalid_iff`: invalid exactly when the specification form is
  `none`;
* `fcvtzs`/`fcvtzu` against the truncating `toInt?` (`fcvtzs_of_toInt?_some`,
  …);
* a flushed subnormal converts to 0 in every mode (`toFixed_of_flushed`), so
  with `FZ = 1` `fcvtpu` of a single or double subnormal is 0 with `IDC`, not 1
  (`fcvtpu_subnormal_fz`); for half the same holds under `FZ16` (no `IDC`,
  `fcvtpu_subnormal_fz16`) but not under `FZ` alone, where it is 1 with inexact
  (`F16.cvtpu32With_subnormal_fz`);
* `fcvtzu(−0.5)` is 0 with inexact only, not invalid, in every environment
  (`F64.cvtzu32With_neg_half`, …).
-/

namespace AArch64Float

open IEEEFloat

variable {f : Format}

/-- The smallest `w`-bit integer, signed or not. -/
abbrev fixedLo (signed : Bool) (w : Nat) : Int := bif signed then -(2 ^ (w - 1) : Int) else 0
/-- The largest `w`-bit integer, signed or not. -/
abbrev fixedHi (signed : Bool) (w : Nat) : Int := bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1

/-- The saturated result of an input without a NaN: the bound on the side of
its sign. -/
abbrev fixedBound (signed : Bool) (w : Nat) (s : Bool) : BitVec w :=
  if s then (bif signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
  else (bif signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w)

section
variable [hf : f.IsWF] (env : Env) (rm : RoundingMode) (signed : Bool) (w : Nat)

omit hf in
/-- `FPToFixed` as unpacking followed by the specification form. -/
theorem toFixed_eq (a : Bits f) :
    Spec.toFixed f env rm signed w a =
      let x := unpacked env a
      let r : BitVec w × Flags :=
        match IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) x with
        | none => saturate signed w x
        | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode x).rat) })
      (r.1, r.2 ||| unpackFlags env a) := by
  unfold Spec.toFixed IEEEFloat.Spec.toInt; rw [unpack1_eq]; rfl

omit hf in
/-- **Agreement with the specification form**: when it is `some t` on the
unpacked operand, the result is `t` as a `w`-bit integer, inexact iff `t` is
not the (unpacked) value, `IDC` iff the operand was flushed under `FZ`. -/
theorem toFixed_of_some {a : Bits f} {t : Int}
    (h : IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) (unpacked env a) = some t) :
    Spec.toFixed f env rm signed w a =
      (BitVec.ofInt w t,
        { precision := ((t : Rat) != (decode (unpacked env a)).rat),
          denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal }) := by
  rw [toFixed_eq]; simp only [h]
  simp only [unpackFlags, HOr.hOr, OrOp.or, Bool.false_or, Bool.or_false]

/-- **Saturation**: when the specification form is `none` on the unpacked
operand, a NaN gives 0 and any other input the bound on the side of its
sign; invalid is raised, inexact is not. -/
theorem toFixed_of_none {a : Bits f}
    (h : IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) (unpacked env a) = none) :
    Spec.toFixed f env rm signed w a =
      (if a.isNaN then 0 else fixedBound signed w a.sign,
        { invalid := true, denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal }) := by
  rw [toFixed_eq]; simp only [h]
  unfold saturate
  rw [isNaN_unpacked, sign_unpacked]
  rfl

/-- A NaN converts to 0 with invalid. -/
theorem toFixed_of_isNaN {a : Bits f} (ha : a.isNaN = true) :
    Spec.toFixed f env rm signed w a = (0, { invalid := true }) := by
  have hn : (unpacked env a).isNaN = true := by rw [isNaN_unpacked]; exact ha
  rw [toFixed_of_none env rm signed w
    ((IEEEFloat.Spec.toIntRound?_eq_none_iff rm _ _ _).2 (.inl hn)), ha,
    isSubnormal_eq_false_of_isNaN ha]
  simp

/-- An infinity converts to the bound of its sign, with invalid. -/
theorem toFixed_of_isInf {a : Bits f} (ha : a.isInf = true) :
    Spec.toFixed f env rm signed w a = (fixedBound signed w a.sign, { invalid := true }) := by
  have hn : (unpacked env a).isInf = true := by rw [isInf_unpacked]; exact ha
  rw [toFixed_of_none env rm signed w
    ((IEEEFloat.Spec.toIntRound?_eq_none_iff rm _ _ _).2 (.inr (.inl hn))),
    Bits.isNaN_eq_false_of_isInf ha, isSubnormal_eq_false_of_isInf ha]
  simp

/-- Invalid is raised exactly when the specification form is `none`. -/
theorem toFixed_invalid_iff (a : Bits f) :
    (Spec.toFixed f env rm signed w a).2.invalid = true ↔
      IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) (unpacked env a) = none := by
  cases h : IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) (unpacked env a) with
  | none => simp [toFixed_of_none env rm signed w h]
  | some t => simp [toFixed_of_some env rm signed w h]

/-- Inexact is raised only by an in-range conversion that changes the value. -/
theorem toFixed_precision_iff (a : Bits f) :
    (Spec.toFixed f env rm signed w a).2.precision = true ↔
      ∃ t, IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) (unpacked env a) = some t ∧
        (t : Rat) ≠ (decode (unpacked env a)).rat := by
  cases h : IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) (unpacked env a) with
  | none => simp [toFixed_of_none env rm signed w h]
  | some t => simp [toFixed_of_some env rm signed w h]

/-- The flags never include divide-by-zero, overflow or underflow. -/
theorem toFixed_flags (a : Bits f) :
    (Spec.toFixed f env rm signed w a).2.divByZero = false ∧
      (Spec.toFixed f env rm signed w a).2.overflow = false ∧
      (Spec.toFixed f env rm signed w a).2.underflow = false := by
  cases h : IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) (unpacked env a) with
  | none => simp [toFixed_of_none env rm signed w h]
  | some t => simp [toFixed_of_some env rm signed w h]

/-! ### The side of an out-of-range input -/

omit hf in
private theorem lo_nonpos : fixedLo signed w ≤ 0 := by
  cases signed
  · show (0 : Int) ≤ 0; exact Int.le_refl 0
  · show -(2 ^ (w - 1) : Int) ≤ 0
    have : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide); omega

omit hf in
private theorem hi_nonneg : 0 ≤ fixedHi signed w := by
  cases signed
  · show (0 : Int) ≤ 2 ^ w - 1
    have : (0 : Int) < 2 ^ w := Int.pow_pos (by decide); omega
  · show (0 : Int) ≤ 2 ^ (w - 1) - 1
    have : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide); omega

/-- A finite input whose rounded integer is below the range saturates to the
lower bound (it is negative). -/
theorem toFixed_of_lt_lo {a : Bits f} (ha : a.isFinite = true)
    (h : IEEEFloat.Spec.roundInt f rm (decode (unpacked env a)) < fixedLo signed w) :
    Spec.toFixed f env rm signed w a =
      (fixedBound signed w true,
        { invalid := true, denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal }) := by
  have hs : a.sign = true := by
    cases hs : a.sign
    · have := IEEEFloat.Spec.roundInt_nonneg (f := f) rm
        (v := decode (unpacked env a)) (by rw [Ref.decode_sign, sign_unpacked, hs])
      have := lo_nonpos signed w; omega
    · rfl
  rw [toFixed_of_none env rm signed w ((IEEEFloat.Spec.toIntRound?_eq_none_iff rm _ _ _).2
    (.inr (.inr ⟨by rw [isFinite_unpacked]; exact ha, .inl h⟩))),
    Bits.isNaN_eq_false_of_isFinite ha, hs]
  rfl

/-- A finite input whose rounded integer is above the range saturates to the
upper bound (it is positive). -/
theorem toFixed_of_hi_lt {a : Bits f} (ha : a.isFinite = true)
    (h : fixedHi signed w < IEEEFloat.Spec.roundInt f rm (decode (unpacked env a))) :
    Spec.toFixed f env rm signed w a =
      (fixedBound signed w false,
        { invalid := true, denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal }) := by
  have hs : a.sign = false := by
    cases hs : a.sign
    · rfl
    · have := IEEEFloat.Spec.roundInt_nonpos (f := f) rm
        (v := decode (unpacked env a)) (by rw [Ref.decode_sign, sign_unpacked, hs])
      have := hi_nonneg signed w; omega
  rw [toFixed_of_none env rm signed w ((IEEEFloat.Spec.toIntRound?_eq_none_iff rm _ _ _).2
    (.inr (.inr ⟨by rw [isFinite_unpacked]; exact ha, .inr h⟩))),
    Bits.isNaN_eq_false_of_isFinite ha, hs]
  rfl

/-- The signed bounds are `INT_MIN` and `INT_MAX`; the unsigned ones 0 and
`2^w - 1`. -/
theorem fixedBound_signed_true : fixedBound true w true = BitVec.ofInt w (-(2 ^ (w - 1) : Int)) := rfl
theorem fixedBound_signed_false : fixedBound true w false = BitVec.ofNat w (2 ^ (w - 1) - 1) := rfl
theorem fixedBound_unsigned_true : fixedBound false w true = 0 := rfl
theorem fixedBound_unsigned_false : fixedBound false w false = BitVec.allOnes w := rfl

/-! ### Input flushing -/

omit hf in
/-- With input flushing off, the specification form is applied to the
operand itself and no `IDC` is raised. -/
theorem toFixed_of_flushes_false (hfl : flushes env f = false) {a : Bits f} {t : Int}
    (h : IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) a = some t) :
    Spec.toFixed f env rm signed w a =
      (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) }) := by
  rw [← unpacked_of_flushes_false hfl a] at h
  rw [toFixed_of_some env rm signed w h, unpacked_of_flushes_false hfl a]
  have : (decide (f ≠ Format.binary16) && env.fz && a.isSubnormal) = false := by
    have := congrArg Flags.denormal (unpackFlags_of_flushes_false hfl a)
    exact this
  rw [this]

/-- A flushed subnormal converts to 0 in every mode, raising only what
unpacking raises (`IDC` under `FZ`, nothing under `FZ16`). -/
theorem toFixed_of_flushed (hfl : flushes env f = true) {a : Bits f} (ha : a.isSubnormal = true) :
    Spec.toFixed f env rm signed w a = (0, unpackFlags env a) := by
  have h : IEEEFloat.Spec.toIntRound? f rm (fixedLo signed w) (fixedHi signed w) (unpacked env a) =
      some 0 := by
    rw [IEEEFloat.Spec.toIntRound?_eq_some_iff, unpacked_of_isSubnormal hfl ha,
      IEEEFloat.Spec.decode_zero hf.wf]
    refine ⟨?_, IEEEFloat.Spec.roundInt_zero rm a.sign, lo_nonpos signed w, hi_nonneg signed w⟩
    exact Bits.isFinite_of_isZero (IEEEFloat.Spec.zero_isZero hf.wf _)
  rw [toFixed_of_some env rm signed w h, unpacked_of_isSubnormal hfl ha, unpackFlags,
    IEEEFloat.Spec.decode_zero hf.wf]
  have h0 : (Value.finite a.sign 0 0 : Value f).rat = 0 := by rw [Ref.rat_eq]; simp [Value.sig]
  simp [h0]

/-- `FZ = 1`: `fcvtpu` of a subnormal of any format but half is 0 (not 1),
raising `IDC` only. -/
theorem fcvtpu_subnormal_fz (hf16 : f ≠ Format.binary16) (hfz : env.fz = true) {a : Bits f}
    (ha : a.isSubnormal = true) : Spec.fcvtpu f env w a = (0, { denormal := true }) := by
  rw [Spec.fcvtpu, toFixed_of_flushed env .up false w (by simp [flushes, hf16, hfz]) ha]
  simp [unpackFlags, hf16, hfz, ha]

end

/-- `FZ16 = 1`: `fcvtpu` of a half subnormal is 0 (not 1), raising nothing. -/
theorem fcvtpu_subnormal_fz16 (env : Env) (w : Nat) (hfz : env.fz16 = true)
    {a : Bits Format.binary16} (ha : a.isSubnormal = true) :
    Spec.fcvtpu Format.binary16 env w a = (0, {}) := by
  rw [Spec.fcvtpu, toFixed_of_flushed env .up false w (by simp [flushes, hfz]) ha]
  simp [unpackFlags]

/-! ### The ten `fcvt*` forms -/

/-- Each `fcvt*` instruction is `toFixed` in its own rounding mode (`z`:
toward zero, `n`: nearest even, `a`: nearest away, `m`: down, `p`: up),
signed (`s`) or unsigned (`u`), so every theorem above applies to it. -/
theorem fcvt_eq_toFixed (env : Env) (w : Nat) :
    Spec.fcvtzs f env w = Spec.toFixed f env .towardZero true w ∧
    Spec.fcvtzu f env w = Spec.toFixed f env .towardZero false w ∧
    Spec.fcvtns f env w = Spec.toFixed f env .nearestEven true w ∧
    Spec.fcvtnu f env w = Spec.toFixed f env .nearestEven false w ∧
    Spec.fcvtas f env w = Spec.toFixed f env .nearestAway true w ∧
    Spec.fcvtau f env w = Spec.toFixed f env .nearestAway false w ∧
    Spec.fcvtms f env w = Spec.toFixed f env .down true w ∧
    Spec.fcvtmu f env w = Spec.toFixed f env .down false w ∧
    Spec.fcvtps f env w = Spec.toFixed f env .up true w ∧
    Spec.fcvtpu f env w = Spec.toFixed f env .up false w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `fcvtzs`, `fcvtzu` and the truncating `toInt?` -/

section
variable [f.IsWF] (env : Env) (w : Nat)

omit [f.IsWF] in
/-- `fcvtzs` agrees with the truncating specification form `toInt?` on the
unpacked operand. -/
theorem fcvtzs_of_toInt?_some {a : Bits f} {t : Int}
    (h : IEEEFloat.Spec.toInt? f (fixedLo true w) (fixedHi true w) (unpacked env a) = some t) :
    Spec.fcvtzs f env w a =
      (BitVec.ofInt w t,
        { precision := ((t : Rat) != (decode (unpacked env a)).rat),
          denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal }) :=
  toFixed_of_some env .towardZero true w (by rw [IEEEFloat.Spec.toIntRound?_towardZero]; exact h)

omit [f.IsWF] in
/-- `fcvtzu` agrees with the truncating `toInt?` on the unpacked operand. -/
theorem fcvtzu_of_toInt?_some {a : Bits f} {t : Int}
    (h : IEEEFloat.Spec.toInt? f (fixedLo false w) (fixedHi false w) (unpacked env a) = some t) :
    Spec.fcvtzu f env w a =
      (BitVec.ofInt w t,
        { precision := ((t : Rat) != (decode (unpacked env a)).rat),
          denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal }) :=
  toFixed_of_some env .towardZero false w (by rw [IEEEFloat.Spec.toIntRound?_towardZero]; exact h)

theorem fcvtzs_of_toInt?_none {a : Bits f}
    (h : IEEEFloat.Spec.toInt? f (fixedLo true w) (fixedHi true w) (unpacked env a) = none) :
    Spec.fcvtzs f env w a =
      (if a.isNaN then 0 else fixedBound true w a.sign,
        { invalid := true, denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal }) :=
  toFixed_of_none env .towardZero true w (by rw [IEEEFloat.Spec.toIntRound?_towardZero]; exact h)

theorem fcvtzu_of_toInt?_none {a : Bits f}
    (h : IEEEFloat.Spec.toInt? f (fixedLo false w) (fixedHi false w) (unpacked env a) = none) :
    Spec.fcvtzu f env w a =
      (if a.isNaN then 0 else fixedBound false w a.sign,
        { invalid := true, denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal }) :=
  toFixed_of_none env .towardZero false w (by rw [IEEEFloat.Spec.toIntRound?_towardZero]; exact h)

end

/-- An operand that is not subnormal converts the same in every
environment (only unpacking reads the FPCR). -/
theorem toFixed_of_not_isSubnormal [f.IsWF] (env : Env) (rm : RoundingMode) (signed : Bool)
    (w : Nat) {a : Bits f} (ha : a.isSubnormal = false) :
    Spec.toFixed f env rm signed w a = Spec.toFixed f Env.default rm signed w a := by
  rw [toFixed_eq, toFixed_eq, unpacked_of_not_isSubnormal env ha,
    unpacked_of_not_isSubnormal Env.default ha, unpackFlags_of_not_isSubnormal env ha,
    unpackFlags_of_not_isSubnormal Env.default ha]

/-! ## Concrete instances -/

/-- `fcvtzu w0, d0` of `−0.5`: 0 with inexact only (not invalid), in every
environment. -/
theorem F64.cvtzu32With_neg_half (env : Env) :
    F64.cvtzu32With env 0xBFE0000000000000#64 = (0, { precision := true }) := by
  show Spec.toFixed Format.binary64 env .towardZero false 32 (0xBFE0000000000000#64 : Bits Format.binary64) = _
  exact (toFixed_of_not_isSubnormal (f := Format.binary64) env .towardZero false 32
    (a := (0xBFE0000000000000#64 : Bits Format.binary64)) (by decide +kernel)).trans (by decide +kernel)

theorem F64.cvtzu64With_neg_half (env : Env) :
    F64.cvtzu64With env 0xBFE0000000000000#64 = (0, { precision := true }) := by
  show Spec.toFixed Format.binary64 env .towardZero false 64 (0xBFE0000000000000#64 : Bits Format.binary64) = _
  exact (toFixed_of_not_isSubnormal (f := Format.binary64) env .towardZero false 64
    (a := (0xBFE0000000000000#64 : Bits Format.binary64)) (by decide +kernel)).trans (by decide +kernel)

theorem F32.cvtzu32With_neg_half (env : Env) :
    F32.cvtzu32With env 0xBF000000#32 = (0, { precision := true }) := by
  show Spec.toFixed Format.binary32 env .towardZero false 32 (0xBF000000#32 : Bits Format.binary32) = _
  exact (toFixed_of_not_isSubnormal (f := Format.binary32) env .towardZero false 32
    (a := (0xBF000000#32 : Bits Format.binary32)) (by decide +kernel)).trans (by decide +kernel)

theorem F16.cvtzu32With_neg_half (env : Env) :
    F16.cvtzu32With env 0xB800#16 = (0, { precision := true }) := by
  show Spec.toFixed Format.binary16 env .towardZero false 32 (0xB800#16 : Bits Format.binary16) = _
  exact (toFixed_of_not_isSubnormal (f := Format.binary16) env .towardZero false 32
    (a := (0xB800#16 : Bits Format.binary16)) (by decide +kernel)).trans (by decide +kernel)

/-- `fcvtpu w0, s0` of the smallest positive subnormal with `FZ = 1`: 0, with
`IDC`. -/
theorem F32.cvtpu32With_subnormal_fz :
    F32.cvtpu32With { fz := true } 0x00000001#32 = (0, { denormal := true }) := by
  decide +kernel

/-- … and with `FZ = 0`: 1, inexact. -/
theorem F32.cvtpu32With_subnormal :
    F32.cvtpu32With Env.default 0x00000001#32 = (1, { precision := true }) := by
  decide +kernel

theorem F64.cvtpu64With_subnormal_fz :
    F64.cvtpu64With { fz := true } 0x0000000000000001#64 = (0, { denormal := true }) := by
  decide +kernel

theorem F64.cvtpu64With_subnormal :
    F64.cvtpu64With Env.default 0x0000000000000001#64 = (1, { precision := true }) := by
  decide +kernel

/-- `fcvtpu w0, h0` of the smallest positive half subnormal with `FZ16 = 1`:
0, without `IDC`. -/
theorem F16.cvtpu32With_subnormal_fz16 :
    F16.cvtpu32With { fz16 := true } 0x0001#16 = (0, {}) := by
  decide +kernel

/-- … but `FZ` alone does not flush half precision: 1, inexact. -/
theorem F16.cvtpu32With_subnormal_fz :
    F16.cvtpu32With { fz := true } 0x0001#16 = (1, { precision := true }) := by
  decide +kernel

end AArch64Float
