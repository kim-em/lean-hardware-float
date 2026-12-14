/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.BitFields

@[expose] public section

/-!
# Lean core's float model: formats and encodings

Lean core gives `Float` and `Float32` a logical model (`Init/Data/Float/Model`):
a `Float.Model.Format` (`mantissaBitsWithoutImplicit`, `exponentBits`), the
unpacked view `Float.Model.UnpackedFloat` (`infinity`, `notANumber`, `zero`,
`finite s m e` with value `±m · 2^e`), and `pack`/`unpack` between it and
`BitVec numBits`.

This file relates them to this library's `Format`, `Bits` and `Value`:

* `Format.toCore f` is the core format of `f`; its `numBits` is `f.width`
  by definition, so `Bits f` is the core's bit vector type;
* `Core.ofValue` is the unpacked view of a decoded value, and
  `Core.unpack_eq`: core's `unpack` is `ofValue ∘ decode`;
* `Core.canon` maps every NaN encoding to core's canonical NaN
  `packedNaN` (sign 0, quiet bit set, payload 0) and leaves every other
  encoding alone.
-/

namespace IEEEFloat

/-- Lean core's model format of a well-formed format: `p - 1` trailing
significand bits and `e` exponent bits. -/
def Format.toCore (f : Format) [h : f.IsWF] : Float.Model.Format where
  mantissaBitsWithoutImplicit := f.fracBits
  hm := by have := h.wf; unfold Format.WF at this; unfold Format.fracBits; lia
  exponentBits := f.e
  he := h.wf.1

namespace Core

open Float.Model UnpackedFloat

variable {f : Format} [hf : f.IsWF]

/-- The core sign of a sign bit. -/
def sgn (s : Bool) : Sign := if s then .negative else .positive

/-- The core's unpacked view of a decoded value. -/
def ofValue : Value f → UnpackedFloat
  | .nan _ _ => .notANumber
  | .inf s => .infinity (sgn s)
  | .finite s be m =>
    if h : (Value.finite s be m : Value f).sig = 0 then .zero (sgn s)
    else .finite (sgn s) (Value.finite s be m : Value f).sig (Value.finite s be m : Value f).qexp
      (Nat.pos_of_ne_zero h)

/-- Core's canonical NaN for every NaN encoding, every other encoding unchanged. -/
def canon (b : Bits f) : Bits f :=
  if b.isNaN then encode (Value.nan false (Value.quietBit f)) else b

theorem numBits_toCore : f.toCore.numBits = f.width := rfl

theorem toCore_fracBits : f.toCore.mantissaBitsWithoutImplicit = f.fracBits := rfl
theorem toCore_e : f.toCore.exponentBits = f.e := rfl

theorem toNat_unpackExponent (b : Bits f) :
    (unpackExponent (spec := f.toCore) b).toNat = b.bexp := by
  show (b.toNat >>> f.fracBits) % 2 ^ f.e = _
  rw [Nat.shiftRight_eq_div_pow]; rfl

theorem toNat_unpackMantissa (b : Bits f) :
    (unpackMantissa (spec := f.toCore) b).toNat = b.frac := by
  show (b.toNat >>> 0) % 2 ^ f.fracBits = _
  rw [Nat.shiftRight_zero]; rfl

theorem ofBitVec_unpackSign (b : Bits f) :
    Sign.ofBitVec (unpackSign (spec := f.toCore) b) = sgn b.sign := by
  have h : (unpackSign (spec := f.toCore) b).toNat = b.toNat / 2 ^ (f.e + f.fracBits) % 2 := by
    show (b.toNat >>> (f.fracBits + f.e)) % 2 ^ 1 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]
  unfold Sign.ofBitVec sgn Bits.sign
  have h2 := Nat.mod_lt (b.toNat / 2 ^ (f.e + f.fracBits)) (show 0 < 2 by decide)
  have e0 : (unpackSign (spec := f.toCore) b = 0#1) ↔ b.toNat / 2 ^ (f.e + f.fracBits) % 2 = 0 := by
    rw [← BitVec.toNat_inj, h]; simp
  by_cases hz : b.toNat / 2 ^ (f.e + f.fracBits) % 2 = 0
  · rw [ite_eq_left (e0.2 hz), hz]; rfl
  · rw [ite_eq_right (fun h' => hz (e0.1 h'))]
    have : b.toNat / 2 ^ (f.e + f.fracBits) % 2 = 1 := by lia
    rw [this]; rfl

theorem finite_congr {s s' : Sign} {m m' : Nat} {e e' : Int} {h : 0 < m} {h' : 0 < m'}
    (hs : s = s') (hm : m = m') (he : e = e') : UnpackedFloat.finite s m e h = .finite s' m' e' h' := by
  subst hs hm he; rfl

theorem unpack_eq (b : Bits f) : UnpackedFloat.unpack f.toCore b = ofValue (decode b) := by
  have hE := toNat_unpackExponent b
  have hM := toNat_unpackMantissa b
  have hS := ofBitVec_unpackSign b
  have eE : (unpackExponent (spec := f.toCore) b = -1#_) ↔ b.bexp = f.maxBExp := by
    rw [← BitVec.toNat_inj, hE, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]; rfl
  have eZ : (unpackExponent (spec := f.toCore) b = 0#_) ↔ b.bexp = 0 := by
    rw [← BitVec.toNat_inj, hE]; simp
  have eM : (unpackMantissa (spec := f.toCore) b = 0#_) ↔ b.frac = 0 := by
    rw [← BitVec.toNat_inj, hM]; simp
  unfold UnpackedFloat.unpack decode
  simp only [hS]
  by_cases h1 : b.bexp = f.maxBExp
  · rw [ite_eq_left (eE.2 h1), ite_eq_left h1]
    by_cases h2 : b.frac = 0
    · rw [ite_eq_left (eM.2 h2), ite_eq_left h2]; rfl
    · rw [ite_eq_right (fun h => h2 (eM.1 h)), ite_eq_right h2]; rfl
  · rw [ite_eq_right (fun h => h1 (eE.1 h)), ite_eq_right h1]
    by_cases h3 : b.bexp = 0
    · rw [ite_eq_left (eZ.2 h3)]
      by_cases h4 : b.frac = 0
      · rw [dite_eq_left (eM.2 h4)]
        dsimp only [ofValue]; rw [dite_eq_left (by simp [Value.sig, h3, h4])]
      · rw [dite_eq_right (fun h => h4 (eM.1 h))]
        dsimp only [ofValue]
        rw [dite_eq_right (by simp [Value.sig, h3, h4])]
        apply finite_congr rfl
        · simp [hM, Value.sig, h3]
        · simp only [Value.qexp, Format.exponentBias, toCore_e, toCore_fracBits, h3, Format.bias]
          erw [hE]; lia
    · rw [ite_eq_right (fun h => h3 (eZ.1 h))]
      dsimp only [ofValue]
      rw [dite_eq_right (by simp [Value.sig, h3])]
      apply finite_congr rfl
      · rw [BitVec.toNat_append_eq_mul_add, hM]; simp [Value.sig, h3, toCore_fracBits]
      · simp only [Value.qexp, Format.exponentBias, toCore_e, Format.bias, toCore_fracBits]
        have : max b.bexp 1 = b.bexp := by lia
        rw [this]; erw [hE]; lia

/-! ## Packing -/

theorem toNat_toBitVec_sgn (s : Bool) : (sgn s).toBitVec.toNat = if s then 1 else 0 := by
  cases s <;> rfl

theorem toNat_packComponents (s : Bool) {be m : Nat} (hbe : be < 2 ^ f.e) (hm : m < 2 ^ f.fracBits) :
    (packComponents f.toCore (sgn s) (BitVec.ofNat _ be) (BitVec.ofNat _ m)).toNat =
      (if s then 2 ^ (f.e + f.fracBits) else 0) + be * 2 ^ f.fracBits + m := by
  unfold packComponents
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add, toNat_toBitVec_sgn,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [toCore_e, toCore_fracBits]
  rw [Nat.mod_eq_of_lt hbe, Nat.mod_eq_of_lt hm]
  cases s
  · simp
  · simp only [ite_true, Nat.one_mul, Nat.pow_add]; rw [Nat.add_mul]

theorem packComponents_eq (s : Bool) {be m : Nat} (hbe : be < 2 ^ f.e) (hm : m < 2 ^ f.fracBits) :
    (packComponents f.toCore (sgn s) (BitVec.ofNat _ be) (BitVec.ofNat _ m) : Bits f) =
      Bits.ofFields s be m :=
  BitVec.eq_of_toNat_eq ((toNat_packComponents s hbe hm).trans (Bits.toNat_ofFields hbe hm).symm)

theorem neg_one_eq_ofNat : (-1#f.toCore.exponentBits) = BitVec.ofNat _ f.maxBExp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes, BitVec.toNat_ofNat, toCore_e,
    Nat.mod_eq_of_lt (Bijection.maxBExp_lt f)]; rfl

theorem packedInfinity_eq (s : Bool) :
    (packedInfinity f.toCore (sgn s) : Bits f) = encode (Value.inf s) := by
  unfold packedInfinity
  rw [neg_one_eq_ofNat, show (0 : BitVec f.toCore.mantissaBitsWithoutImplicit) = BitVec.ofNat _ 0 from rfl]
  exact packComponents_eq s (Bijection.maxBExp_lt f) (Nat.two_pow_pos _)

theorem packedZero_eq (s : Bool) :
    (packedZero f.toCore (sgn s) : Bits f) = encode (Value.zero s : Value f) :=
  packComponents_eq s (Nat.two_pow_pos _) (Nat.two_pow_pos _)

theorem packedNaN_eq : (packedNaN f.toCore : Bits f) = encode (Value.nan false (Value.quietBit f)) := by
  have hq : Value.quietBit f < 2 ^ f.fracBits := Bits.quietBit_lt hf.wf
  unfold packedNaN
  have e : (1#f.toCore.mantissaBitsWithoutImplicit <<< (f.toCore.mantissaBitsWithoutImplicit - 1)) =
      BitVec.ofNat _ (Value.quietBit f) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [toCore_fracBits, Value.quietBit, Nat.shiftLeft_eq]
    have : 1 % 2 ^ f.fracBits = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow
      (by have := hf.wf.2; unfold Format.fracBits; lia))
    rw [this, Nat.one_mul]
  rw [neg_one_eq_ofNat, e]
  exact packComponents_eq false (Bijection.maxBExp_lt f) hq

/-- `pack` of a finite core value at a quantum exponent of the format. -/
theorem pack_finite_eq (neg : Bool) {m : Nat} {Q : Int} (hm0 : 0 < m) (hm : m < 2 ^ f.p)
    (hQ : f.minQuantumExp ≤ Q) :
    (pack f.toCore (.finite (sgn neg) m Q hm0) : Bits f) =
      encode (if f.maxQuantumExp < Q then Value.inf neg
        else if m < 2 ^ f.fracBits then .finite neg 0 m
        else .finite neg (Q - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits)) := by
  have hb := Grid.bias_eq hf.wf
  have hp := Grid.two_pow_p hf.wf
  have hQe : f.minQuantumExp = 1 - (f.bias : Int) - f.fracBits := rfl
  have hQx : f.maxQuantumExp = (f.bias : Int) - f.fracBits := rfl
  have hemin : f.emin = 1 - (f.bias : Int) := rfl
  have hmaxB : f.maxBExp = 2 ^ f.e - 1 := rfl
  unfold UnpackedFloat.pack
  have hbias : f.toCore.exponentBias = f.bias := rfl
  rw [hbias]
  have hB : (((Q + f.bias + f.fracBits).toNat : Nat) : Int) = Q + f.bias + f.fracBits := by
    rw [Int.toNat_of_nonneg]; lia
  have hmB : f.toCore.mantissaBits = 1 + f.fracBits := rfl
  by_cases ho : f.maxQuantumExp < Q
  · rw [ite_eq_left ho, ite_eq_left (by simp only [toCore_e, toCore_fracBits]; lia)]
    exact packedInfinity_eq neg
  · rw [ite_eq_right ho, ite_eq_right (by simp only [toCore_e, toCore_fracBits]; lia)]
    have hBlt : (Q + f.bias + f.fracBits).toNat < 2 ^ f.e := by lia
    by_cases hs : m < 2 ^ f.fracBits
    · rw [ite_eq_right (by
          have := (Nat.log2_lt (Nat.pos_iff_ne_zero.mp hm0)).2 hs; rw [hmB]; lia), ite_eq_left hs]
      exact packComponents_eq neg (Nat.two_pow_pos _) hs
    · have hm' : m - 2 ^ f.fracBits < 2 ^ f.fracBits := by lia
      have hl : m.log2 = f.fracBits :=
        (Nat.log2_eq_iff (Nat.pos_iff_ne_zero.mp hm0)).2 ⟨by lia, by rw [Nat.pow_succ]; lia⟩
      rw [ite_eq_left (by rw [hmB]; lia), ite_eq_right hs]
      have e1 : (BitVec.ofNat f.toCore.mantissaBitsWithoutImplicit m) =
          BitVec.ofNat _ (m - 2 ^ f.fracBits) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, toCore_fracBits, Nat.mod_eq_of_lt hm']
        rw [show m = (m - 2 ^ f.fracBits) + 2 ^ f.fracBits * 1 by lia, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hm']
        lia
      have e2 : (Q - (f.emin - f.fracBits) + 1).toNat = (Q + f.bias + f.fracBits).toNat := by lia
      rw [e1, e2]
      exact packComponents_eq neg hBlt hm'

theorem pack_zero_eq (s : Bool) :
    (pack f.toCore (.zero (sgn s)) : Bits f) = encode (Value.zero s : Value f) :=
  packedZero_eq s

theorem pack_infinity_eq (s : Bool) :
    (pack f.toCore (.infinity (sgn s)) : Bits f) = encode (Value.inf s : Value f) :=
  packedInfinity_eq s

theorem pack_notANumber_eq :
    (pack f.toCore .notANumber : Bits f) = encode (Value.nan false (Value.quietBit f)) :=
  packedNaN_eq

end Core
end IEEEFloat
