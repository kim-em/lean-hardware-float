/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Add

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# Fast conversions: between formats, and from integers

A finite nonzero source value `sig · 2^qexp` is rounded directly by
`roundCore` (its significand has at most 53 bits).  An integer of
magnitude below `2^63` is rounded directly; a magnitude in `[2^63, 2^64)`
is first halved with a sticky bit (round to odd), which has 63 bits and so
rounds identically (`roundBits_of_rto`).
-/

namespace X86Float
namespace Fast

open Ref

/-- Format conversion on `UInt64` encodings. -/
def convertU (src dst : Format) (Cs Cd : Consts) (rm : RoundingMode) (ua : UInt64) :
    UInt64 × Flags :=
  let be := bexpU Cs ua
  let fr := fracU Cs ua
  if finNZ Cs be fr then
    let r := roundCore Cd rm (signU Cs ua) (sigU Cs be fr) (qexpU Cs be)
    (r.1, r.2 ||| { denormal := be == 0 })
  else
    let r := Ref.convert src dst rm (BitVec.ofNat _ ua.toNat)
    (r.1.toNat.toUInt64, r.2)

/-- Round `(-1)^neg · mag` (`mag < 2^64`). -/
@[inline] def ofMagU (C : Consts) (rm : RoundingMode) (neg : Bool) (mag : UInt64) : UInt64 × Flags :=
  if mag = 0 then (0, {})
  else if mag < 0x8000000000000000 then roundCore C rm neg mag 0
  else roundCore C rm neg ((mag >>> 1) ||| (mag &&& 1)) 1

/-- Integer to float. -/
def ofIntU (f : Format) (C : Consts) (rm : RoundingMode) (n : Int) : UInt64 × Flags :=
  if n.natAbs < 2 ^ 64 then ofMagU C rm (decide (n < 0)) n.natAbs.toUInt64
  else
    let r := Ref.ofInt f rm n
    (r.1.toNat.toUInt64, r.2)

section
variable {f : Format}

theorem isSubnormal_finite_nz {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) :
    (Value.finite s be m : Value f).isSubnormal = (be == 0) := by
  simp only [Value.isSubnormal, Value.cls]
  cases be with
  | zero => have : m ≠ 0 := by omega
            simp [this]
  | succ => simp

theorem convertU_eq {src dst : Format} (hs : Good src) (hd : Good dst) (rm : RoundingMode)
    (a : Bits src) :
    (BitVec.ofNat dst.width (convertU src dst (Consts.of src) (Consts.of dst) rm a.toNat.toUInt64).1.toNat,
      (convertU src dst (Consts.of src) (Consts.of dst) rm a.toNat.toUInt64).2) =
      Ref.convert src dst rm a := by
  unfold convertU
  dsimp only
  split
  · rename_i h
    obtain ⟨hda, -, hza⟩ := finNZ_spec hs a h
    unfold Ref.convert
    have hsig := sigU_toNat hs a a.sign
    have hq := qexpU_eq hs a a.sign
    have hl := sigU_lt hs a
    have hp := sig_pos_of_nz (f := src) a.sign _ _ hza
    rw [← hsig] at hp
    have hne : (Value.finite a.sign a.bexp a.frac : Value src).sig ≠ 0 := by omega
    simp only [hda, hne, ite_false, isSubnormal_finite_nz hza]
    have h63 : (sigU (Consts.of src) (bexpU (Consts.of src) a.toNat.toUInt64)
        (fracU (Consts.of src) a.toNat.toUInt64)).toNat < 2 ^ 63 := by
      have : 2 ^ src.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hs.p53
      have : 2 ^ 53 < 2 ^ 63 := by decide
      omega
    have := roundCore_eq dst hd rm a.sign _ (qexpU (Consts.of src) (bexpU (Consts.of src) a.toNat.toUInt64)) hp h63
    rw [hsig, hq] at this
    simp only [Value.sign]
    rw [signU_eq hs, hq, ← this, beq_toNat, bexpU_toNat hs]
    rfl
  · simp [toU_toNat hs, toU_toNat hd]

theorem lor_and_one (m : Nat) : m / 2 ||| m % 2 = rto m 2 := by
  rw [rto_eq]
  have := Nat.mod_two_eq_zero_or_one m
  rcases this with h | h
  · rw [h, Nat.or_zero]; simp [h]
  · rw [h, lor_one]; split <;> omega

theorem ofMagU_eq (hf : Good f) (rm : RoundingMode) (neg : Bool) (mag : UInt64) :
    (BitVec.ofNat f.width (ofMagU (Consts.of f) rm neg mag).1.toNat, (ofMagU (Consts.of f) rm neg mag).2)
      = finiteInt f rm (if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat) 0 false := by
  unfold ofMagU finiteInt
  by_cases h0 : mag = 0
  · subst h0; simp [encode, Value.zero, ofFields_eq]
  · have h0' : mag.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.1 (by simpa using h))
    have hne : (if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat) ≠ 0 := by
      split <;> omega
    have hneg : decide ((if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat) < 0) = neg := by
      cases neg <;> simp [h0'] <;> omega
    have habs : (if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat).natAbs = mag.toNat := by
      split <;> simp
    simp only [h0, hne, ite_false, hneg, habs]
    split
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt] at hlt
      exact roundCore_eq f hf rm neg mag 0 (by omega) (by simpa using hlt)
    · rename_i hge
      rw [UInt64.lt_iff_toNat_lt] at hge
      simp only [UInt64.toNat_ofNat] at hge
      have hc : ((mag >>> 1) ||| (mag &&& 1)).toNat = rto mag.toNat 2 := by
        rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_and, Nat.shiftRight_eq_div_pow]
        simp only [UInt64.toNat_one]
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact lor_and_one _
      have hlt := mag.toNat_lt
      have hc1 : 2 ^ 62 ≤ rto mag.toNat 2 := by
        have := (rto_even mag.toNat 2 (2 ^ 62) (by decide) (by decide)).1
        false_or_by_contra; rename_i h; have := this.2 (by omega); omega
      have hc2 : rto mag.toNat 2 < 2 ^ 63 := by
        have := (rto_even mag.toNat 2 (2 ^ 63) (by decide) (by decide)).1
        exact this.1 (by omega)
      rw [roundBits_of_rto f rm neg mag.toNat 1 (rto mag.toNat 2) 0 1 Nat.one_pos
        (by have := hf.p3; omega) (by unfold rtoAt; rw [scale_eq]; simp)
        (Or.inl (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by have := hf.p53; omega)) hc1))]
      rw [← hc]
      exact roundCore_eq f hf rm neg _ 1 (by rw [hc]; omega) (by rw [hc]; exact hc2)

theorem ofIntU_eq (hf : Good f) (rm : RoundingMode) (n : Int) :
    (BitVec.ofNat f.width (ofIntU f (Consts.of f) rm n).1.toNat, (ofIntU f (Consts.of f) rm n).2)
      = Ref.ofInt f rm n := by
  unfold ofIntU
  split
  · rename_i h
    rw [ofMagU_eq hf]
    unfold Ref.ofInt
    congr 1
    rw [toNat_toUInt64_of_lt h]
    by_cases hn : n < 0
    · simp [hn]; omega
    · simp [hn]; omega
  · simp [toU_toNat hf]

end

end Fast
end X86Float
