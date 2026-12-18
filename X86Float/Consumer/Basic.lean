/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.Scaling
public import X86Float.Theory.DoubleRounding
public import X86Float.Theory.Compare
public import X86Float.Theory.ToInt
public import IEEEFloat.Theory.Monotone
public import IEEEFloat.Theory.Characterisation
public import X86Float.Theory.Representable
public import X86Float.C.Basic
public import X86Float.C.Fast

open IEEEFloat

@[expose] public section

/-!
# Consumer sequences: instruction-level operations and shared lemmas

The builtin sequences of the assembly library (`X86Float.Consumer.*`) are written as Lean
functions over the API operations (`X86Float.F32`, `X86Float.F64`), one step per instruction.
This module adds the few instruction-level operations the API does not have, on the low lane
(`BitVec 64` for the `…pd`/`…sd` forms, `BitVec 32` for `…ps`/`…ss`): the packed logical
operations `andpd orpd xorpd andnpd` (and `ps`), and the compare-to-mask `cmpunordsd`/`ss`.
The upper lane of a packed logical operation is the instruction semantics' business, as for
every scalar operation (docs/SPEC.md §7).  These are definitions of this namespace only;
nothing here changes the specification.
-/

namespace X86Float
namespace Consumer

/-! ## Instruction-level operations (low lane) -/

/-- `andpd`: bitwise AND (low 64 bits). -/
def andpd (a b : UInt64) : UInt64 := a &&& b
/-- `orpd`: bitwise OR (low 64 bits). -/
def orpd (a b : UInt64) : UInt64 := a ||| b
/-- `xorpd`: bitwise XOR (low 64 bits). -/
def xorpd (a b : UInt64) : UInt64 := a ^^^ b
/-- `andnpd dst, src`: `~dst & src` (low 64 bits). -/
def andnpd (a b : UInt64) : UInt64 := ~~~a &&& b
/-- `andps`: bitwise AND (low 32 bits). -/
def andps (a b : UInt32) : UInt32 := a &&& b
/-- `orps`: bitwise OR (low 32 bits). -/
def orps (a b : UInt32) : UInt32 := a ||| b
/-- `xorps`: bitwise XOR (low 32 bits). -/
def xorps (a b : UInt32) : UInt32 := a ^^^ b
/-- `andnps dst, src`: `~dst & src` (low 32 bits). -/
def andnps (a b : UInt32) : UInt32 := ~~~a &&& b

/-- `cmpunordsd a, b` (`cmpsd` predicate 3): all ones if `a` or `b` is a NaN, else zero.
Only the result is modelled (the instruction raises invalid for a signalling NaN and the
denormal flag for a subnormal operand, but no sequence here reads flags it produces). -/
def cmpunordsd (a b : UInt64) : UInt64 :=
  if F64.unordered ⟨a⟩ ⟨b⟩ then 0xFFFFFFFFFFFFFFFF else 0
/-- `cmpunordss a, b`. -/
def cmpunordss (a b : UInt32) : UInt32 :=
  if F32.unordered ⟨a⟩ ⟨b⟩ then 0xFFFFFFFF else 0

/-! ## Constants -/

/-- `2^63` as a `double`. -/
def F64two63 : BitVec 64 := 0x43E0000000000000#64
/-- `2^63` as a `float`. -/
def F32two63 : BitVec 32 := 0x5F000000#32
/-- The sign bit of a 64-bit integer, `0x8000000000000000`. -/
def signBit64 : BitVec 64 := 0x8000000000000000#64

/-- The intermediate format of the halving step: 63 bits of precision and a 15-bit exponent
(binary128's range), so that `uint64` values are normal and round-to-odd at 63 bits is
exactly `(n >> 1) | (n & 1)` doubled. -/
def wide63 : Format := ⟨15, 63⟩

theorem wide63_wf : wide63.WF := by decide

theorem F64two63_toRat : (decode (f := Format.binary64) F64two63).toRat? = some (2 ^ (63 : Int)) := by
  decide +kernel

theorem F32two63_toRat : (decode (f := Format.binary32) F32two63).toRat? = some (2 ^ (63 : Int)) := by
  decide +kernel

end Consumer

/-! ## Shared lemmas -/

open RatPow Grid

variable {f : Format}

namespace Consumer

/-- `finite` of a representable rational: that value exactly, no flags. -/
theorem finite_of_representable (hf : f.WF) (rm : RoundingMode) {q : Rat} (zs : Bool)
    (hq : Representable f q) :
    (decode (Spec.finite f rm q zs).1).toRat? = some q ∧ (Spec.finite f rm q zs).2 = {} ∧
      (decode (Spec.finite f rm q zs).1).isFinite = true := by
  unfold Spec.finite
  by_cases h0 : q = 0
  · simp only [h0, ↓reduceIte]
    rw [show encode (Value.zero zs : Value f) = Spec.zero f zs from rfl, Spec.decode_zero hf]
    simp [Value.toRat?, Value.sig, Value.isFinite]
  · simp only [h0, ↓reduceIte, roundBits_def]
    obtain ⟨be, m, h1, h2, h3, h4⟩ := round_of_representable hf rm hq h0
    rw [h1, decode_encode h2, h4, ← h3, h1]
    exact ⟨rfl, rfl, rfl⟩

/-- `finite` of a representable rational does not depend on the rounding mode. -/
theorem finite_mode (hf : f.WF) (rm rm' : RoundingMode) {q : Rat} (zs : Bool)
    (hq : Representable f q) : Spec.finite f rm q zs = Spec.finite f rm' q zs := by
  unfold Spec.finite
  by_cases h0 : q = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte, roundBits_def]
    obtain ⟨be, m, h1, h2, h3, h4⟩ := round_of_representable hf rm hq h0
    obtain ⟨be', m', h1', h2', h3', h4'⟩ := round_of_representable hf rm' hq h0
    have he := Value.finite_eq_of_toRat? hf h2 h2' rfl (by rw [← h1, ← h1', h3, h3'])
    generalize round f rm q = R at h1 h4
    generalize round f rm' q = R' at h1' h4'
    obtain ⟨R1, R2⟩ := R
    obtain ⟨R1', R2'⟩ := R'
    simp only at h1 h4 h1' h4' ⊢
    rw [h1, h4, h1', h4', he]

/-- A finite value of magnitude at least `2^emin` is not subnormal. -/
theorem isSubnormal_false_of_le {v : Value f} (hv : v.Valid) {r : Rat}
    (h : v.toRat? = some r) (hr : (2 : Rat) ^ f.emin ≤ r.abs) : v.isSubnormal = false := by
  cases v with
  | inf _ => rfl
  | nan _ _ => simp [Value.toRat?] at h
  | finite s be m =>
    simp only [Value.isSubnormal, Value.cls]
    by_cases hb : be = 0
    · subst hb
      by_cases hm : m = 0
      · simp [hm]
      · exfalso
        rw [Value.toRat?_finite, Option.some.injEq, Value.sig_finite_zero, Value.qexp_finite_zero,
          Rat.mul_assoc] at h
        subst h
        rw [abs_signRat_mul _ (natMul_pow_nonneg _ _)] at hr
        have h1 : ((m : Nat) : Rat) * 2 ^ f.minQuantumExp < 2 ^ (f.minQuantumExp + (f.fracBits : Nat)) :=
          (natMul_lt_pow _).mpr hv.2
        rw [show f.minQuantumExp + ((f.fracBits : Nat) : Int) = f.emin by
          unfold Format.minQuantumExp; lia] at h1
        exact absurd hr (Rat.not_le.mpr h1)
    · simp [hb]

theorem Nat.xor_two_pow_of_lt {m k : Nat} (h : m < 2 ^ k) : m ^^^ 2 ^ k = 2 ^ k + m := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i k with hi | hi | hi
  · rw [Nat.testBit_two_pow_add_gt hi]; simp [Nat.ne_of_gt hi]
  · subst hi; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]; simp
  · have h1 : m.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by lia) (by lia)))
    have h2 : (2 ^ k + m).testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by lia) hi
      rw [Nat.pow_succ] at this; lia)
    rw [h1, h2]; simp [Nat.ne_of_lt hi]

end Consumer

end X86Float
