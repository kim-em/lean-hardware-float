/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Literal.ConvertCorrect
public import X86Float.Fast.Csimp
public import X86Float.Theory.ClassTables
public import X86Float.Theory.Representable

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Bits.isFinite.eq_1
  have := @IEEEFloat.Bits.isZero.eq_1
  trivial
namespace X86Float.Bits
export IEEEFloat.Bits (isFinite.eq_1 isZero.eq_1)
end X86Float.Bits
-- END GENERATED ALIASES

/-!
# Literal conversion: the Clinger fast path

For a binary64 target, a decimal `m · 10^e` with `0 < m < 2^53` and
`|e| ≤ 22` is the product (`e ≥ 0`) or quotient (`e < 0`) of two exactly
representable binary64 values: `m` itself, and `10^|e| = 5^|e| · 2^|e|`
with `5^22 < 2^53`.  A single correctly rounded multiplication or division
of exact operands rounds the exact rational once, so the result and the
flags are those of `ofDecimal` (Clinger, *How to read floating point
numbers accurately*, 1990).  The same holds for binary32 with `m < 2^24`
and `|e| ≤ 10` (`5^10 < 2^24`).

The fast path runs entirely on the library's fixed-width implementations:
`F64.ofUInt64With` encodes `m`, a table holds the encodings of `10^k`, and
`F64.mulWith` / `F64.divWith` (compiled as `Fast.F64.mulWith` /
`Fast.F64.divWith` through `@[csimp]`, 64- and 128-bit integer arithmetic)
do the one rounding.  It is proved equal to the specification
(`clinger64_eq`, `clinger32_eq`) from the specification of `Spec.mul` /
`Spec.div` (`Spec.mul_finite`, `Spec.div_finite`): no `Nat` power or big
quotient is involved.

`ofDecimalFast` tries the fast path and otherwise runs the exact
big-integer fallback `ofDecimalImpl`; it is what code compiled after this
file runs for `ofDecimal` (`ofDecimal_eq_ofDecimalFast`, which supersedes
the core's `@[csimp]` to `ofDecimalImpl`), and `toBitsFast` is what it runs
for `Literal.toBits` (`toBits_eq_toBitsFast`).
-/

namespace X86Float
namespace LitConv

open RatPow Grid

variable {f : Format}

/-! ## Exactly representable operands -/

/-- The encoding of a rational (exact when the rational is representable;
the mode is then irrelevant). -/
def exactBits (f : Format) (q : Rat) : Bits f := (roundBits f .nearestEven q).1

theorem emin_nonpos (hf : f.WF) : f.emin ≤ 0 := by
  unfold Format.emin Format.bias
  unfold Format.WF at hf
  have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- `a · 2^k` is representable when `a ≤ 2^p`, `0 ≤ k` and `p + k ≤ emax`. -/
theorem representable_natMul (hf : f.WF) {a k : Nat} (ha : a ≤ 2 ^ f.p)
    (hk : (f.p : Int) + k ≤ f.emax) : Representable f ((a * 2 ^ k : Nat) : Rat) := by
  have hQ : f.minQuantumExp ≤ (k : Int) := by
    have := emin_nonpos hf
    unfold Format.minQuantumExp; omega
  have hq : ((a * 2 ^ k : Nat) : Rat) = (a : Rat) * 2 ^ (k : Int) := by
    rw [Rat.natCast_mul, two_zpow_natCast]
  rw [hq]
  apply representable_of_onGrid hf (onGrid_natMul hf ha hQ)
  rw [Rat.abs_of_nonneg (natMul_pow_nonneg _ _)]
  have h1 : (a : Rat) * 2 ^ (k : Int) ≤ (2 : Rat) ^ ((f.p : Int) + k) := by
    rw [two_zpow_add, two_zpow_natCast f.p]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ha) (Rat.le_of_lt (two_zpow_pos _))
  exact Rat.le_trans h1 (Rat.le_trans (two_zpow_le_two_zpow hk) (pow_emax_le_maxFiniteRat hf))

/-- The facts about the encoding of a representable `q ≥ 1` that the
multiplication and division specifications need. -/
theorem exactBits_facts (hf : f.WF) {q : Rat} (hrep : Representable f q) (hq : 1 ≤ q) :
    (exactBits f q).isFinite = true ∧ (decode (exactBits f q)).rat = q ∧
      (exactBits f q).sign = false ∧ (exactBits f q).isSubnormal = false ∧
      (exactBits f q).isZero = false := by
  have hq0 : q ≠ 0 := fun h => by subst h; exact absurd hq (by decide)
  have hqpos : ¬ q < 0 := fun h => absurd (Std.lt_of_lt_of_le h (Rat.le_trans (by decide) hq)) (Rat.lt_irrefl)
  obtain ⟨be, m, h1, hv, h3, -⟩ := round_of_representable hf .nearestEven hrep hq0
  simp only [hqpos, decide_false] at h1 hv
  have hd : decode (exactBits f q) = .finite false be m := by
    unfold exactBits roundBits
    generalize round f .nearestEven q = R at h1
    obtain ⟨v, fl⟩ := R
    simp only at h1 ⊢
    rw [h1]; exact decode_encode hv
  rw [h1] at h3
  have hrat : (decode (exactBits f q)).rat = q := by
    rw [hd]; unfold Value.rat; rw [h3]; rfl
  have hsub : be ≠ 0 := by
    intro hbe; subst hbe
    rw [Value.toRat?_finite, Value.qexp_finite_zero, Value.sig_finite_zero, Option.some.injEq] at h3
    have hm : m < 2 ^ f.fracBits := hv.2
    have hlt : (m : Rat) * 2 ^ f.minQuantumExp < (2 : Rat) ^ f.emin := by
      have : f.emin = f.minQuantumExp + (f.fracBits : Nat) := by unfold Format.minQuantumExp; omega
      rw [this, two_zpow_add, two_zpow_natCast f.fracBits, Rat.mul_comm (2 ^ f.minQuantumExp)]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hm) (two_zpow_pos _)
    have hle : (2 : Rat) ^ f.emin ≤ 1 := two_zpow_le_two_zpow (j := f.emin) (k := 0) (emin_nonpos hf)
    rw [← h3, show Value.signRat false = 1 from rfl, Rat.one_mul] at hq
    exact absurd (Std.lt_of_lt_of_le (Std.lt_of_le_of_lt hq hlt) hle) (Rat.lt_irrefl)
  have hsign : (exactBits f q).sign = false := by
    have := hd
    unfold decode at this
    split at this
    · split at this <;> simp at this
    · simp only [Value.finite.injEq] at this; exact this.1
  refine ⟨by simp [Bits.isFinite, hd, Value.isFinite], hrat, hsign, ?_, ?_⟩
  · simp [Bits.isSubnormal, hd, Value.isSubnormal, Value.cls, hsub]
  · simp [Bits.isZero, hd, Value.isZero, Value.cls, hsub]

theorem or_empty' (a : Flags) : (a ||| {}) = a := by
  cases a; simp only [HOr.hOr, OrOp.or, Bool.or_false]

theorem denormalFlag_exact (hf : f.WF) {x y : Rat} (hx : Representable f x) (hx1 : 1 ≤ x)
    (hy : Representable f y) (hy1 : 1 ≤ y) :
    Spec.denormalFlag f [exactBits f x, exactBits f y] = {} := by
  simp [Spec.denormalFlag, (exactBits_facts hf hx hx1).2.2.2.1, (exactBits_facts hf hy hy1).2.2.2.1]

theorem rat_pos_of_one_le {x : Rat} (h : 1 ≤ x) : 0 < x := Std.lt_of_lt_of_le (by decide) h

/-- **One rounding of an exact product**: multiplying the encodings of two
representable rationals `≥ 1` rounds their exact product, with its flags. -/
theorem mul_exactBits (hf : f.WF) (rm : RoundingMode) {x y : Rat} (hx : Representable f x)
    (hx1 : 1 ≤ x) (hy : Representable f y) (hy1 : 1 ≤ y) :
    Spec.mul f rm (exactBits f x) (exactBits f y) = roundBits f rm (x * y) := by
  obtain ⟨ax, rx, sx, -, -⟩ := exactBits_facts hf hx hx1
  obtain ⟨ay, ry, sy, -, -⟩ := exactBits_facts hf hy hy1
  rw [Spec.mul_finite ax ay, denormalFlag_exact hf hx hx1 hy hy1, or_empty', rx, ry]
  have : x * y ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (rat_pos_of_one_le hx1) (rat_pos_of_one_le hy1))
  simp [Spec.finite, this]

/-- **One rounding of an exact quotient.** -/
theorem div_exactBits (hf : f.WF) (rm : RoundingMode) {x y : Rat} (hx : Representable f x)
    (hx1 : 1 ≤ x) (hy : Representable f y) (hy1 : 1 ≤ y) :
    Spec.div f rm (exactBits f x) (exactBits f y) = roundBits f rm (x / y) := by
  obtain ⟨ax, rx, sx, -, -⟩ := exactBits_facts hf hx hx1
  obtain ⟨ay, ry, sy, -, zy⟩ := exactBits_facts hf hy hy1
  rw [Spec.div_finite ax ay zy, denormalFlag_exact hf hx hx1 hy hy1, or_empty', rx, ry]
  have : x / y ≠ 0 := by
    rw [Rat.div_def]
    exact Rat.ne_of_gt (Rat.mul_pos (rat_pos_of_one_le hx1) (Rat.inv_pos.mpr (rat_pos_of_one_le hy1)))
  simp [Spec.finite, this]

/-! ## The fast paths -/

/-- Encodings of `10^k`, `k ≤ 22`, in binary64 (computed once). -/
def pow10Tab64 : Array (Bits Format.binary64) :=
  Array.ofFn (n := 23) fun k => exactBits Format.binary64 ((10 ^ k.val : Nat) : Rat)

/-- Encodings of `10^k`, `k ≤ 10`, in binary32 (computed once). -/
def pow10Tab32 : Array (Bits Format.binary32) :=
  Array.ofFn (n := 11) fun k => exactBits Format.binary32 ((10 ^ k.val : Nat) : Rat)

theorem size_pow10Tab64 : pow10Tab64.size = 23 := Array.size_ofFn
theorem size_pow10Tab32 : pow10Tab32.size = 11 := Array.size_ofFn

/-- Clinger's fast path for binary64: `some` of the correctly rounded
`m · 10^e` when `0 < m < 2^53` and `|e| ≤ 22`, otherwise `none`. -/
def clinger64 (rm : RoundingMode) (m : Nat) (e : Int) : Option (BitVec 64 × Flags) :=
  if h : 0 < m ∧ m < 2 ^ 53 ∧ e.natAbs < 23 then
    let a := (F64.ofUInt64With .nearestEven (BitVec.ofNat 64 m)).1
    let b := pow10Tab64[e.natAbs]'(by rw [size_pow10Tab64]; exact h.2.2)
    some (if 0 ≤ e then F64.mulWith rm a b else F64.divWith rm a b)
  else none

/-- Clinger's fast path for binary32: `0 < m < 2^24` and `|e| ≤ 10`. -/
def clinger32 (rm : RoundingMode) (m : Nat) (e : Int) : Option (BitVec 32 × Flags) :=
  if h : 0 < m ∧ m < 2 ^ 24 ∧ e.natAbs < 11 then
    let a := (F32.ofUInt64With .nearestEven (BitVec.ofNat 64 m)).1
    let b := pow10Tab32[e.natAbs]'(by rw [size_pow10Tab32]; exact h.2.2)
    some (if 0 ≤ e then F32.mulWith rm a b else F32.divWith rm a b)
  else none

/-- `ofUInt64With` encodes a nonzero `m < 2^64` as `exactBits`. -/
theorem ofInt_exactBits (f : Format) {m : Nat} (hm : 0 < m) :
    (Spec.ofInt f .nearestEven (m : Int)).1 = exactBits f (m : Rat) := by
  have : (m : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hm)
  simp only [Spec.ofInt_eq_legacy, Legacy.ofInt, Spec.finite, exactBits, Rat.intCast_natCast, this, ↓reduceIte]

theorem one_le_natCast {n : Nat} (h : 0 < n) : (1 : Rat) ≤ (n : Rat) := by
  exact_mod_cast h

/-- The shared core of both fast paths. -/
theorem clinger_core (f : Format) (hf : f.WF) (rm : RoundingMode) {m k : Nat} (hm : 0 < m)
    (hmp : m ≤ 2 ^ f.p) (h5 : 5 ^ k ≤ 2 ^ f.p) (hk : (f.p : Int) + k ≤ f.emax) (e : Int)
    (he : e.natAbs = k) :
    (if 0 ≤ e then Spec.mul f rm (exactBits f (m : Rat)) (exactBits f ((10 ^ k : Nat) : Rat))
      else Spec.div f rm (exactBits f (m : Rat)) (exactBits f ((10 ^ k : Nat) : Rat))) =
      ofDecimal f rm m e := by
  have hrm : Representable f (m : Rat) := by
    have := representable_natMul hf (k := 0) hmp (by have := emin_nonpos hf; unfold Format.emin at this; omega)
    simpa using this
  have hr10 : Representable f ((10 ^ k : Nat) : Rat) := by
    rw [ten_pow_split]; exact representable_natMul hf h5 hk
  have h1 : (1 : Rat) ≤ ((10 ^ k : Nat) : Rat) := one_le_natCast (Nat.pow_pos (by decide))
  unfold ofDecimal
  split
  · rename_i h0
    rw [mul_exactBits hf rm hrm (one_le_natCast hm) hr10 h1, show e = (k : Int) by omega, ten_zpow_natCast]
  · rename_i h0
    rw [div_exactBits hf rm hrm (one_le_natCast hm) hr10 h1, show e = -(k : Int) by omega, Rat.zpow_neg,
      ten_zpow_natCast, Rat.div_def]

theorem clinger64_eq (rm : RoundingMode) {m : Nat} {e : Int} {r : BitVec 64 × Flags}
    (h : clinger64 rm m e = some r) : r = ofDecimal Format.binary64 rm m e := by
  unfold clinger64 at h
  split at h
  · rename_i hc
    obtain ⟨hm, hm53, he⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    have ha : (F64.ofUInt64With .nearestEven (BitVec.ofNat 64 m)).1 = exactBits Format.binary64 (m : Rat) := by
      unfold F64.ofUInt64With
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ofInt_exactBits _ hm
    have hb : pow10Tab64[e.natAbs]'(by rw [size_pow10Tab64]; exact he) =
        exactBits Format.binary64 ((10 ^ e.natAbs : Nat) : Rat) := by
      simp only [pow10Tab64, Array.getElem_ofFn]
    rw [ha, hb]
    have h5 : 5 ^ e.natAbs ≤ 2 ^ 53 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (by decide : 5 ^ 22 ≤ 2 ^ 53)
    exact clinger_core Format.binary64 Format.binary64_wf rm hm (by show m ≤ 2 ^ 53; omega) h5
      (by show (53 : Int) + e.natAbs ≤ 1023; omega) e rfl
  · simp at h

theorem clinger32_eq (rm : RoundingMode) {m : Nat} {e : Int} {r : BitVec 32 × Flags}
    (h : clinger32 rm m e = some r) : r = ofDecimal Format.binary32 rm m e := by
  unfold clinger32 at h
  split at h
  · rename_i hc
    obtain ⟨hm, hm24, he⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    have ha : (F32.ofUInt64With .nearestEven (BitVec.ofNat 64 m)).1 = exactBits Format.binary32 (m : Rat) := by
      unfold F32.ofUInt64With
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ofInt_exactBits _ hm
    have hb : pow10Tab32[e.natAbs]'(by rw [size_pow10Tab32]; exact he) =
        exactBits Format.binary32 ((10 ^ e.natAbs : Nat) : Rat) := by
      simp only [pow10Tab32, Array.getElem_ofFn]
    rw [ha, hb]
    have h5 : 5 ^ e.natAbs ≤ 2 ^ 24 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (by decide : 5 ^ 10 ≤ 2 ^ 24)
    exact clinger_core Format.binary32 Format.binary32_wf rm hm (by show m ≤ 2 ^ 24; omega) h5
      (by show (24 : Int) + e.natAbs ≤ 127; omega) e rfl
  · simp at h

/-- The fast path for any format: binary64 and binary32 have one, other
formats none. -/
def clinger (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) : Option (Bits f × Flags) :=
  if h : f = Format.binary64 then h ▸ clinger64 rm m e
  else if h : f = Format.binary32 then h ▸ clinger32 rm m e
  else none

theorem clinger_eq (f : Format) (rm : RoundingMode) {m : Nat} {e : Int} {r : Bits f × Flags}
    (h : clinger f rm m e = some r) : r = ofDecimal f rm m e := by
  unfold clinger at h
  split at h
  · rename_i hf; subst hf; exact clinger64_eq rm h
  split at h
  · rename_i hf; subst hf; exact clinger32_eq rm h
  · simp at h

/-- Correctly rounded `m · 10^e`: the Clinger fast path where it applies,
otherwise the exact fallback `ofDecimalImpl`. -/
def ofDecimalFast (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) : Bits f × Flags :=
  match clinger f rm m e with
  | some r => r
  | none => ofDecimalImpl f rm m e

theorem ofDecimalFast_eq (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) :
    ofDecimalFast f rm m e = ofDecimal f rm m e := by
  unfold ofDecimalFast
  split
  · rename_i r h; exact clinger_eq f rm h
  · exact ofDecimalImpl_eq f rm m e

/-- **The fast path equals the fallback**: wherever Clinger's path applies,
it agrees with the exact big-integer conversion `ofDecimalImpl`, bits and
flags. -/
theorem clinger_eq_ofDecimalImpl (f : Format) (rm : RoundingMode) {m : Nat} {e : Int}
    {r : Bits f × Flags} (h : clinger f rm m e = some r) : r = ofDecimalImpl f rm m e := by
  rw [clinger_eq f rm h, ofDecimalImpl_eq]

/-- Compiled code runs the fast path, then the exact fallback. -/
@[csimp] theorem ofDecimal_eq_ofDecimalFast : @ofDecimal = @ofDecimalFast := by
  funext f rm m e; exact (ofDecimalFast_eq f rm m e).symm

/-- `Literal.toBits` with the Clinger fast path.  The core's
`Literal.toBits` was compiled before the `@[csimp]` lemma above, so it runs
`ofDecimalImpl`; this one is what code compiled after this file runs. -/
def toBitsFast (f : Format) (rm : RoundingMode) (l : IEEEFloat.Literal) : Bits f × Flags :=
  match l.kind with
  | .decimal => ofDecimalFast f rm l.mant l.exp
  | .hex => ofHexImpl f rm l.mant l.exp

/-- Compiled code runs `Literal.toBits` with the Clinger fast path. -/
@[csimp] theorem toBits_eq_toBitsFast : @IEEEFloat.Literal.toBits = @toBitsFast := by
  funext f rm l
  obtain ⟨k, m, e, ty⟩ := l
  cases k
  · exact (ofDecimalFast_eq f rm m e).symm
  · exact (ofHexImpl_eq f rm m e).symm

end LitConv
end X86Float
