/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

@[expose] public section

/-!
# Binary floating-point formats

A format is given by its exponent width `e` and its precision `p`, where `p`
*includes* the hidden bit (IEEE 754-2019 §3.3).  An encoding has
`1 + e + (p - 1)` bits: the sign, the biased exponent and the trailing
significand field.
-/

namespace IEEEFloat

/-- A binary interchange-style format: `e` exponent bits and precision `p`
(including the hidden bit). -/
structure Format where
  /-- Exponent field width. -/
  e : Nat
  /-- Precision, including the hidden bit. -/
  p : Nat
deriving DecidableEq, Repr, Inhabited

namespace Format

/-- Well-formedness: `e ≥ 2` and `p ≥ 3`.  Three precision bits leave two
fraction bits, enough for a quiet bit and a nonzero signalling payload. -/
def WF (f : Format) : Prop := 2 ≤ f.e ∧ 3 ≤ f.p

instance (f : Format) : Decidable f.WF := inferInstanceAs (Decidable (_ ∧ _))

/-- Width of the trailing significand field. -/
def fracBits (f : Format) : Nat := f.p - 1

/-- Total width of an encoding. -/
def width (f : Format) : Nat := 1 + f.e + f.fracBits

/-- The exponent bias, `2^(e-1) - 1`. -/
def bias (f : Format) : Nat := 2 ^ (f.e - 1) - 1

/-- The all-ones biased exponent, used by infinities and NaNs. -/
def maxBExp (f : Format) : Nat := 2 ^ f.e - 1

/-- Largest unbiased exponent of a finite value. -/
def emax (f : Format) : Int := f.bias

/-- Smallest unbiased exponent of a normal value. -/
def emin (f : Format) : Int := 1 - (f.bias : Int)

/-- binary16 (IEEE half precision). -/
def binary16 : Format := ⟨5, 11⟩
/-- bfloat16. -/
def bfloat16 : Format := ⟨8, 8⟩
/-- binary32 (`float`). -/
def binary32 : Format := ⟨8, 24⟩
/-- binary64 (`double`). -/
def binary64 : Format := ⟨11, 53⟩
/-- binary128.  Specified, but never tested against hardware. -/
def binary128 : Format := ⟨15, 113⟩

/-- The smallest well-formed format: 64 encodings, every class present. -/
def tiny33 : Format := ⟨3, 3⟩

theorem binary32_width : binary32.width = 32 := rfl
theorem binary64_width : binary64.width = 64 := rfl
theorem binary16_width : binary16.width = 16 := rfl
theorem bfloat16_width : bfloat16.width = 16 := rfl

theorem binary32_wf : binary32.WF := by decide
theorem binary64_wf : binary64.WF := by decide
theorem binary16_wf : binary16.WF := by decide
theorem bfloat16_wf : bfloat16.WF := by decide
theorem binary128_wf : binary128.WF := by decide
theorem tiny33_wf : tiny33.WF := by decide

/-- Well-formedness as a class, so that a lemma assuming it is found by
instance resolution, by direct application and as a `simp` rule alike.
Every named format is an instance; for a variable format with `hf : f.WF`,
use `haveI : f.IsWF := ⟨hf⟩`. -/
class IsWF (f : Format) : Prop where
  wf : f.WF

instance : IsWF binary16 := ⟨binary16_wf⟩
instance : IsWF bfloat16 := ⟨bfloat16_wf⟩
instance : IsWF binary32 := ⟨binary32_wf⟩
instance : IsWF binary64 := ⟨binary64_wf⟩
instance : IsWF binary128 := ⟨binary128_wf⟩
instance : IsWF tiny33 := ⟨tiny33_wf⟩

end Format

end IEEEFloat
