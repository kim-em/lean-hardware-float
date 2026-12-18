/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.ConvertCorrect
public import IEEEFloat.Literal.Bounded
public import IEEEFloat.Literal.Tiny
public import IEEEFloat.Theory.Representable
public import IEEEFloat.Fast.Mul
public import IEEEFloat.Fast.Div
public import IEEEFloat.Fast.Conv
public import IEEEFloat.C.Permitted

open IEEEFloat

public section

/-!
# Literal conversion: the Clinger fast path

For a binary64 target, a decimal `m · 10^e` with `0 < m < 2^53` and
`|e| ≤ 22` is the product (`e ≥ 0`) or quotient (`e < 0`) of two exactly
representable binary64 values: `m` itself, and `10^|e| = 5^|e| · 2^|e|`
with `5^22 < 2^53`.  A single correctly rounded multiplication or division
of exact operands rounds the exact rational once, so the result and the
flags are those of `ofDecimal` (Clinger, *How to read floating point
numbers accurately*, 1990).  The same holds for binary32 with `m < 2^24`
and `|e| ≤ 10` (`5^10 < 2^24`).  The operands are normal and so is the
result, so the policy of the one rounding does not matter; the fast path
uses the reference policy `C.refPolicy`.

The fast path runs on the fixed-width kernels of `IEEEFloat.Fast`:
`Fast.ofIntUP` encodes `m`, a table holds the encodings of `10^k`, and
`Fast.mulUP` / `Fast.divUP` (64- and 128-bit integer arithmetic) do the
one rounding.  It is proved equal to the specification (`clinger64_eq`,
`clinger32_eq`) through `Fast.mulUP_eq`, `Fast.divUP_eq` and the finite
case of `Spec.mul` / `Spec.div`: no `Nat` power or big quotient is involved.

`ofDecimalFast` tries the fast path and otherwise runs the exact
big-integer fallback `ofDecimalImpl`; it is what code compiled after this
file runs for `ofDecimal` (`ofDecimal_eq_ofDecimalFast`, which supersedes
the `@[csimp]` to `ofDecimalImpl`), and `toBitsFast` is what it runs for
`CLiteral.toBits` (`toBits_eq_toBitsFast`).  The bounded scan
(`IEEEFloat/Literal/Bounded.lean`) was compiled before this file, so
`DLit.toBitsFast` and `parseToBitsFast` are its copies that finish a
decimal with `ofDecimalFast`, and the `@[csimp]` lemmas at the end route
code compiled after this file to them.  `DLit.toBitsBeforeFast` is the same
for `DLit.toBitsBefore` (tininess before rounding), which the AArch64
binary64 and binary32 parsers call.
-/

namespace IEEEFloat
namespace LitConv

open RatPow Grid

variable {f : Format}

/-! ## Exactly representable operands -/

/-- The encoding of a rational (exact when the rational is representable;
the mode is then irrelevant). -/
private def exactBits (f : Format) (q : Rat) : Bits f := (roundBits f .nearestEven q).1

theorem emin_nonpos (hf : f.WF) : f.emin ≤ 0 := by
  unfold Format.emin Format.bias
  unfold Format.WF at hf
  have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by lia)
  lia

/-- `a · 2^k` is representable when `a ≤ 2^p`, `0 ≤ k` and `p + k ≤ emax`. -/
theorem representable_natMul (hf : f.WF) {a k : Nat} (ha : a ≤ 2 ^ f.p)
    (hk : (f.p : Int) + k ≤ f.emax) : Representable f ((a * 2 ^ k : Nat) : Rat) := by
  have hQ : f.minQuantumExp ≤ (k : Int) := by
    have := emin_nonpos hf
    unfold Format.minQuantumExp; lia
  have hq : ((a * 2 ^ k : Nat) : Rat) = (a : Rat) * 2 ^ (k : Int) := by
    rw [Rat.natCast_mul, RatPow.two_zpow_natCast]
  rw [hq]
  apply representable_of_onGrid hf (onGrid_natMul hf ha hQ)
  rw [Rat.abs_of_nonneg (natMul_pow_nonneg _ _)]
  have h1 : (a : Rat) * 2 ^ (k : Int) ≤ (2 : Rat) ^ ((f.p : Int) + k) := by
    rw [RatPow.two_zpow_add, RatPow.two_zpow_natCast f.p]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ha) (Rat.le_of_lt (two_zpow_pos _))
  exact Rat.le_trans h1 (Rat.le_trans (two_zpow_le_two_zpow hk) (pow_emax_le_maxFiniteRat hf))

/-- The facts about the encoding of a representable `q ≥ 1` that the
multiplication and division specifications need: a positive normal
finite value equal to `q`. -/
private theorem exactBits_facts (hf : f.WF) {q : Rat} (hrep : Representable f q) (hq : 1 ≤ q) :
    (∃ be m, decode (exactBits f q) = .finite false be m) ∧ (decode (exactBits f q)).rat = q ∧
      (exactBits f q).isSubnormal = false ∧ (exactBits f q).isZero = false := by
  have hq0 : q ≠ 0 := fun h => by subst h; exact absurd hq (by decide)
  have hqpos : ¬ q < 0 := fun h => absurd (Std.lt_of_lt_of_le h (Rat.le_trans (by decide) hq)) (Rat.lt_irrefl)
  obtain ⟨be, m, h1, hv, h3, -⟩ := round_of_representable hf .nearestEven hrep hq0
  simp only [hqpos, decide_false] at h1 hv
  have hd : decode (exactBits f q) = .finite false be m := by
    unfold exactBits; rw [roundBits_def]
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
      have : f.emin = f.minQuantumExp + (f.fracBits : Nat) := by unfold Format.minQuantumExp; lia
      rw [this, RatPow.two_zpow_add, RatPow.two_zpow_natCast f.fracBits, Rat.mul_comm (2 ^ f.minQuantumExp)]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hm) (two_zpow_pos _)
    have hle : (2 : Rat) ^ f.emin ≤ 1 := two_zpow_le_two_zpow (j := f.emin) (k := 0) (emin_nonpos hf)
    rw [← h3, show Value.signRat false = 1 from rfl, Rat.one_mul] at hq
    exact absurd (Std.lt_of_lt_of_le (Std.lt_of_le_of_lt hq hlt) hle) (Rat.lt_irrefl)
  refine ⟨⟨be, m, hd⟩, hrat, ?_, ?_⟩
  · simp [Bits.isSubnormal, hd, Value.isSubnormal, Value.cls, hsub]
  · simp [Bits.isZero, hd, Value.isZero, Value.cls, hsub]

theorem rat_pos_of_one_le {x : Rat} (h : 1 ≤ x) : 0 < x := Std.lt_of_lt_of_le (by decide) h

/-- The reference policy rounds a nonzero finite result as `roundBits`. -/
theorem refPolicy_finite (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) (zs : Bool) :
    C.refPolicy.finite f rm q zs = roundBits f rm q := by
  simp [Policy.finite, hq, Policy.roundBits, Policy.round, C.refPolicy, roundBits, roundBitsWith]

/-- **One rounding of an exact product**: multiplying the encodings of two
representable rationals `≥ 1` rounds their exact product, with its flags. -/
private theorem mul_exactBits (hf : f.WF) (rm : RoundingMode) {x y : Rat} (hx : Representable f x)
    (hx1 : 1 ≤ x) (hy : Representable f y) (hy1 : 1 ≤ y) :
    Spec.mul C.refPolicy f rm (exactBits f x) (exactBits f y) = roundBits f rm (x * y) := by
  obtain ⟨⟨bx, mx, dx⟩, rx, -, -⟩ := exactBits_facts hf hx hx1
  obtain ⟨⟨by', my, dy⟩, ry, -, -⟩ := exactBits_facts hf hy hy1
  have h0 : x * y ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (rat_pos_of_one_le hx1) (rat_pos_of_one_le hy1))
  rw [dx] at rx; rw [dy] at ry
  have hn : C.refPolicy.nan.nan2 (exactBits f x) (exactBits f y) = none := by
    simp [C.refPolicy, C.refNaN, Bits.isNaN, dx, dy, Value.isNaN]
  have hfl : C.refPolicy.flushInput f = none := rfl
  have hden : C.refPolicy.denormalFlag f [exactBits f x, exactBits f y] = {} := rfl
  unfold Spec.mul Policy.unpack2
  rw [hfl]; simp only; rw [hn]; simp only [dx, dy]
  rw [hden, Flags.or_empty, rx, ry, refPolicy_finite rm h0]

/-- **One rounding of an exact quotient.** -/
private theorem div_exactBits (hf : f.WF) (rm : RoundingMode) {x y : Rat} (hx : Representable f x)
    (hx1 : 1 ≤ x) (hy : Representable f y) (hy1 : 1 ≤ y) :
    Spec.div C.refPolicy f rm (exactBits f x) (exactBits f y) = roundBits f rm (x / y) := by
  obtain ⟨⟨bx, mx, dx⟩, rx, -, -⟩ := exactBits_facts hf hx hx1
  obtain ⟨⟨by', my, dy⟩, ry, -, zy⟩ := exactBits_facts hf hy hy1
  have h0 : x / y ≠ 0 := by
    rw [Rat.div_def]
    exact Rat.ne_of_gt (Rat.mul_pos (rat_pos_of_one_le hx1) (Rat.inv_pos.mpr (rat_pos_of_one_le hy1)))
  rw [Bits.isZero, dy] at zy
  rw [dx] at rx; rw [dy] at ry
  have hn : C.refPolicy.nan.nan2 (exactBits f x) (exactBits f y) = none := by
    simp [C.refPolicy, C.refNaN, Bits.isNaN, dx, dy, Value.isNaN]
  have hfl : C.refPolicy.flushInput f = none := rfl
  have hden : C.refPolicy.denormalFlag f [exactBits f x, exactBits f y] = {} := rfl
  unfold Spec.div Policy.unpack2
  rw [hfl]; simp only; rw [hn]; simp only [dx, dy, zy, Bool.false_eq_true, ↓reduceIte]
  rw [hden, Flags.or_empty, rx, ry, refPolicy_finite rm h0]

/-! ## The fixed-width operations -/

/-- `Fast.mulUP` at the reference policy, on encodings. -/
@[inline] private def mulBits (f : Format) (K : Fast.Consts) (rm : RoundingMode) (a b : Bits f) :
    Bits f × Flags :=
  let r := Fast.mulUP C.refPolicy f K rm a.toNat.toUInt64 b.toNat.toUInt64
  (BitVec.ofNat f.width r.1.toNat, r.2)

/-- `Fast.divUP` at the reference policy, on encodings. -/
@[inline] private def divBits (f : Format) (K : Fast.Consts) (rm : RoundingMode) (a b : Bits f) :
    Bits f × Flags :=
  let r := Fast.divUP C.refPolicy f K rm a.toNat.toUInt64 b.toNat.toUInt64
  (BitVec.ofNat f.width r.1.toNat, r.2)

/-- `Fast.ofIntUP` at the reference policy, on encodings. -/
@[inline] private def ofIntBits (f : Format) (K : Fast.Consts) (rm : RoundingMode) (n : Int) :
    Bits f × Flags :=
  let r := Fast.ofIntUP C.refPolicy f K rm n
  (BitVec.ofNat f.width r.1.toNat, r.2)

private theorem mulBits_eq (hf : Fast.Good f) (rm : RoundingMode) (a b : Bits f) :
    mulBits f (Fast.Consts.of f) rm a b = Spec.mul C.refPolicy f rm a b :=
  (Fast.mulUP_eq C.refPolicy C.refNaN_lawful hf rm a b).trans (Ref.mul_eq_spec _ _ _ a b)

private theorem divBits_eq (hf : Fast.Good f) (rm : RoundingMode) (a b : Bits f) :
    divBits f (Fast.Consts.of f) rm a b = Spec.div C.refPolicy f rm a b := by
  refine (Fast.divUP_eq C.refPolicy C.refNaN_lawful hf rm a b).trans (Ref.div_eq_spec _ _ _ ?_ a b)
  intro a b h
  simp only [C.refPolicy, C.refNaN] at h
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp_all

private theorem ofIntBits_eq (hf : Fast.Good f) (rm : RoundingMode) (n : Int) :
    ofIntBits f (Fast.Consts.of f) rm n = Spec.ofInt C.refPolicy f rm n :=
  (Fast.ofIntUP_eq C.refPolicy hf rm n).trans (Ref.ofInt_eq_spec _ _ _ n)

/-! ## The fast paths -/

/-- The kernel constants of binary64 (computed once). -/
def consts64 : Fast.Consts := Fast.Consts.of Format.binary64

/-- The kernel constants of binary32 (computed once). -/
def consts32 : Fast.Consts := Fast.Consts.of Format.binary32

/-- Encodings of `10^k`, `k ≤ 22`, in binary64 (computed once, in integer
arithmetic: `10^k` is exact). -/
def pow10Tab64 : Array (Bits Format.binary64) :=
  Array.ofFn (n := 23) fun k =>
    (ofIntBits Format.binary64 consts64 .nearestEven ((10 ^ k.val : Nat) : Int)).1

/-- Encodings of `10^k`, `k ≤ 10`, in binary32 (computed once, in integer
arithmetic). -/
def pow10Tab32 : Array (Bits Format.binary32) :=
  Array.ofFn (n := 11) fun k =>
    (ofIntBits Format.binary32 consts32 .nearestEven ((10 ^ k.val : Nat) : Int)).1

theorem size_pow10Tab64 : pow10Tab64.size = 23 := Array.size_ofFn
theorem size_pow10Tab32 : pow10Tab32.size = 11 := Array.size_ofFn

/-- Clinger's fast path for binary64: `some` of the correctly rounded
`m · 10^e` when `0 < m < 2^53` and `|e| ≤ 22`, otherwise `none`. -/
def clinger64 (rm : RoundingMode) (m : Nat) (e : Int) : Option (BitVec 64 × Flags) :=
  if h : 0 < m ∧ m < 2 ^ 53 ∧ e.natAbs < 23 then
    let a := (ofIntBits Format.binary64 consts64 .nearestEven m).1
    let b := pow10Tab64[e.natAbs]'(by rw [size_pow10Tab64]; exact h.2.2)
    some (if 0 ≤ e then mulBits _ consts64 rm a b else divBits _ consts64 rm a b)
  else none

/-- Clinger's fast path for binary32: `0 < m < 2^24` and `|e| ≤ 10`. -/
def clinger32 (rm : RoundingMode) (m : Nat) (e : Int) : Option (BitVec 32 × Flags) :=
  if h : 0 < m ∧ m < 2 ^ 24 ∧ e.natAbs < 11 then
    let a := (ofIntBits Format.binary32 consts32 .nearestEven m).1
    let b := pow10Tab32[e.natAbs]'(by rw [size_pow10Tab32]; exact h.2.2)
    some (if 0 ≤ e then mulBits _ consts32 rm a b else divBits _ consts32 rm a b)
  else none

/-- `Spec.ofInt` encodes a nonzero `m` as `exactBits`. -/
private theorem ofInt_exactBits (f : Format) {m : Nat} (hm : 0 < m) :
    (Spec.ofInt C.refPolicy f .nearestEven (m : Int)).1 = exactBits f (m : Rat) := by
  have : ((m : Int) : Rat) ≠ 0 := by rw [Rat.intCast_natCast]; exact Rat.ne_of_gt (by exact_mod_cast hm)
  unfold Spec.ofInt; rw [refPolicy_finite _ this, Rat.intCast_natCast]; rfl

theorem one_le_natCast {n : Nat} (h : 0 < n) : (1 : Rat) ≤ (n : Rat) := by
  exact_mod_cast h

/-- The shared core of both fast paths. -/
private theorem clinger_core (f : Format) (hf : f.WF) (rm : RoundingMode) {m k : Nat} (hm : 0 < m)
    (hmp : m ≤ 2 ^ f.p) (h5 : 5 ^ k ≤ 2 ^ f.p) (hk : (f.p : Int) + k ≤ f.emax) (e : Int)
    (he : e.natAbs = k) :
    (if 0 ≤ e then Spec.mul C.refPolicy f rm (exactBits f (m : Rat)) (exactBits f ((10 ^ k : Nat) : Rat))
      else Spec.div C.refPolicy f rm (exactBits f (m : Rat)) (exactBits f ((10 ^ k : Nat) : Rat))) =
      ofDecimal f rm m e := by
  have hrm : Representable f (m : Rat) := by
    have := representable_natMul hf (k := 0) hmp (by have := emin_nonpos hf; unfold Format.emin at this; lia)
    simpa using this
  have hr10 : Representable f ((10 ^ k : Nat) : Rat) := by
    rw [ten_pow_split]; exact representable_natMul hf h5 hk
  have h1 : (1 : Rat) ≤ ((10 ^ k : Nat) : Rat) := one_le_natCast (Nat.pow_pos (by decide))
  unfold ofDecimal
  split
  · rename_i h0
    rw [mul_exactBits hf rm hrm (one_le_natCast hm) hr10 h1, show e = (k : Int) by lia, ten_zpow_natCast]
  · rename_i h0
    rw [div_exactBits hf rm hrm (one_le_natCast hm) hr10 h1, show e = -(k : Int) by lia, Rat.zpow_neg,
      ten_zpow_natCast, Rat.div_def]

theorem clinger64_eq (rm : RoundingMode) {m : Nat} {e : Int} {r : BitVec 64 × Flags}
    (h : clinger64 rm m e = some r) : r = ofDecimal Format.binary64 rm m e := by
  unfold clinger64 at h
  split at h
  · rename_i hc
    obtain ⟨hm, hm53, he⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    have ha : (ofIntBits Format.binary64 consts64 .nearestEven m).1 = exactBits Format.binary64 (m : Rat) := by
      rw [show consts64 = Fast.Consts.of Format.binary64 from rfl, ofIntBits_eq Fast.good_binary64]
      exact ofInt_exactBits _ hm
    have hb : pow10Tab64[e.natAbs]'(by rw [size_pow10Tab64]; exact he) =
        exactBits Format.binary64 ((10 ^ e.natAbs : Nat) : Rat) := by
      simp only [pow10Tab64, Array.getElem_ofFn]
      rw [show consts64 = Fast.Consts.of Format.binary64 from rfl, ofIntBits_eq Fast.good_binary64]
      exact ofInt_exactBits _ (Nat.pow_pos (by decide))
    rw [ha, hb, show consts64 = Fast.Consts.of Format.binary64 from rfl, mulBits_eq Fast.good_binary64,
      divBits_eq Fast.good_binary64]
    have h5 : 5 ^ e.natAbs ≤ 2 ^ 53 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) (by decide : 5 ^ 22 ≤ 2 ^ 53)
    exact clinger_core Format.binary64 Format.binary64_wf rm hm (by show m ≤ 2 ^ 53; lia) h5
      (by show (53 : Int) + e.natAbs ≤ 1023; lia) e rfl
  · simp at h

theorem clinger32_eq (rm : RoundingMode) {m : Nat} {e : Int} {r : BitVec 32 × Flags}
    (h : clinger32 rm m e = some r) : r = ofDecimal Format.binary32 rm m e := by
  unfold clinger32 at h
  split at h
  · rename_i hc
    obtain ⟨hm, hm24, he⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    have ha : (ofIntBits Format.binary32 consts32 .nearestEven m).1 = exactBits Format.binary32 (m : Rat) := by
      rw [show consts32 = Fast.Consts.of Format.binary32 from rfl, ofIntBits_eq Fast.good_binary32]
      exact ofInt_exactBits _ hm
    have hb : pow10Tab32[e.natAbs]'(by rw [size_pow10Tab32]; exact he) =
        exactBits Format.binary32 ((10 ^ e.natAbs : Nat) : Rat) := by
      simp only [pow10Tab32, Array.getElem_ofFn]
      rw [show consts32 = Fast.Consts.of Format.binary32 from rfl, ofIntBits_eq Fast.good_binary32]
      exact ofInt_exactBits _ (Nat.pow_pos (by decide))
    rw [ha, hb, show consts32 = Fast.Consts.of Format.binary32 from rfl, mulBits_eq Fast.good_binary32,
      divBits_eq Fast.good_binary32]
    have h5 : 5 ^ e.natAbs ≤ 2 ^ 24 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) (by decide : 5 ^ 10 ≤ 2 ^ 24)
    exact clinger_core Format.binary32 Format.binary32_wf rm hm (by show m ≤ 2 ^ 24; lia) h5
      (by show (24 : Int) + e.natAbs ≤ 127; lia) e rfl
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

private theorem ofDecimalFast_eq (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) :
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

/-- `CLiteral.toBits` with the Clinger fast path.  The core's
`CLiteral.toBits` was compiled before the `@[csimp]` lemma above, so it runs
`ofDecimalImpl`; this one is what code compiled after this file runs. -/
def toBitsFast (f : Format) (rm : RoundingMode) (l : IEEEFloat.CLiteral) : Bits f × Flags :=
  match l.kind with
  | .decimal => ofDecimalFast f rm l.mant l.exp
  | .hex => ofHexImpl f rm l.mant l.exp

/-- Compiled code runs `CLiteral.toBits` with the Clinger fast path. -/
@[csimp] theorem toBits_eq_toBitsFast : @IEEEFloat.CLiteral.toBits = @toBitsFast := by
  funext f rm l
  obtain ⟨k, m, e, ty⟩ := l
  cases k
  · exact (ofDecimalFast_eq f rm m e).symm
  · exact (ofHexImpl_eq f rm m e).symm

/-! ## The Clinger fast path in the bounded scan -/

/-- `DLit.toBits` finishing a decimal with the Clinger fast path. -/
def DLit.toBitsFast (f : Format) (rm : RoundingMode) (l : DLit) : Bits f × Flags :=
  DLit.toBitsWith ofDecimalFast f rm l

theorem DLit.toBitsFast_eq (f : Format) (rm : RoundingMode) (l : DLit) :
    DLit.toBitsFast f rm l = DLit.toBits f rm l :=
  DLit.toBitsWith_eq (fun f rm m e => ofDecimalFast_eq f rm m e) f rm l

@[csimp] theorem DLit.toBits_eq_toBitsFast : @DLit.toBits = @DLit.toBitsFast := by
  funext f rm l; exact (DLit.toBitsFast_eq f rm l).symm

/-- `DLit.toBitsBefore` (tininess before rounding) finishing a decimal with
the Clinger fast path.  Not a `@[csimp]` target: the binary128 callers of
`DLit.toBitsBefore` keep the integer-only path that has no fast path at that
format. -/
def DLit.toBitsBeforeFast (f : Format) (rm : RoundingMode) (l : DLit) : Bits f × Flags :=
  let r := DLit.toBitsFast f rm l
  (r.1, { r.2 with underflow :=
    r.2.precision && !r.2.overflow &&
      (r.2.underflow || ((decide (Bits.bexp r.1 ≤ 1) || !decide f.WF) && DLit.tinyBefore f l)) })

theorem DLit.toBitsBeforeFast_eq (f : Format) (rm : RoundingMode) (l : DLit) :
    DLit.toBitsBeforeFast f rm l = DLit.toBitsBefore f rm l := by
  unfold DLit.toBitsBeforeFast DLit.toBitsBefore; rw [DLit.toBitsFast_eq]

/-- `Literal.parseToBits` with bounded work and the Clinger fast path. -/
def parseToBitsFast (f : Format) (rm : RoundingMode) (s : String) :
    Except ParseError (Bits f × Flags) := do
  let l ← parseCFloatDs s
  pure (DLit.toBitsFast f rm l)

@[csimp] theorem parseToBits_eq_fast : @Literal.parseToBits = @parseToBitsFast := by
  funext f rm s
  unfold Literal.parseToBits parseToBitsFast
  rw [parseCFloat_eq_ds]
  cases parseCFloatDs s with
  | error e => rfl
  | ok l =>
    simp only [DLit.toBitsFast_eq, DLit.toBits_eq]
    rfl

end LitConv
end IEEEFloat
