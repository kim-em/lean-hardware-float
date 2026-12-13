/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Env

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Format.intWide.eq_1
  have := @IEEEFloat.Format.wide.eq_1
  trivial
namespace X86Float.Format
export IEEEFloat.Format (intWide.eq_1 wide.eq_1)
end X86Float.Format
-- END GENERATED ALIASES

/-!
# Environment theorems

* Under the default environment every environment-aware operation is its
  masked specification (`EnvOps.*_default`).
* Sticky flags are monotone along a sequence of operations
  (`Env.update_flags_le`, `Env.updates_flags_le`).
* DAZ and FTZ act as stated (`EnvOps.daz_*`, `EnvOps.rounded_ftz`).
* For binary32 and binary64 the unbounded-exponent formats of conversions
  are the expected ones (`Format.convWide_*`, `Format.intWide_*`).
-/

namespace X86Float

namespace Flags

/-- Flag inclusion. -/
def le (a b : Flags) : Prop :=
  (a.invalid → b.invalid) ∧ (a.denormal → b.denormal) ∧ (a.divByZero → b.divByZero) ∧
  (a.overflow → b.overflow) ∧ (a.underflow → b.underflow) ∧ (a.precision → b.precision)

instance instLE : LE Flags := ⟨le⟩

theorem le_refl (a : Flags) : a ≤ a := ⟨id, id, id, id, id, id⟩

theorem le_trans {a b c : Flags} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  ⟨fun h => h₂.1 (h₁.1 h), fun h => h₂.2.1 (h₁.2.1 h), fun h => h₂.2.2.1 (h₁.2.2.1 h),
   fun h => h₂.2.2.2.1 (h₁.2.2.2.1 h), fun h => h₂.2.2.2.2.1 (h₁.2.2.2.2.1 h),
   fun h => h₂.2.2.2.2.2 (h₁.2.2.2.2.2 h)⟩

theorem le_or_left (a b : Flags) : a ≤ (a ||| b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp [HOr.hOr, OrOp.or, h]

theorem le_or_right (a b : Flags) : b ≤ (a ||| b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp [HOr.hOr, OrOp.or, h]

theorem or_none (a : Flags) : (a ||| {}) = a := by
  cases a; simp [HOr.hOr, OrOp.or]

end Flags

/-! ## Sticky flags -/

theorem Env.update_flags_le {α : Type} (env : Env) (o : Outcome α) :
    env.flags ≤ (env.update o).flags := Flags.le_or_left _ _

theorem Env.update_raised_le {α : Type} (env : Env) (o : Outcome α) :
    o.raised ≤ (env.update o).flags := Flags.le_or_right _ _

/-- Updating keeps everything but the sticky flags. -/
theorem Env.update_control {α : Type} (env : Env) (o : Outcome α) :
    (env.update o).rc = env.rc ∧ (env.update o).ftz = env.ftz ∧
    (env.update o).daz = env.daz ∧ (env.update o).masks = env.masks :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Sticky flags along a sequence of outcomes. -/
def Env.updates {α : Type} (env : Env) (os : List (Outcome α)) : Env := os.foldl Env.update env

theorem Env.updates_flags_le {α : Type} (env : Env) (os : List (Outcome α)) :
    env.flags ≤ (env.updates os).flags := by
  induction os generalizing env with
  | nil => exact Flags.le_refl _
  | cons o os ih =>
    exact Flags.le_trans (Env.update_flags_le env o) (ih (env.update o))

/-! ## The unbounded-exponent formats of conversions -/

/-- `cvtss2sd`: the conversion's unbounded-exponent format is `binary64.wide`. -/
theorem Format.convWide_binary32_binary64 :
    Format.convWide .binary32 .binary64 = Format.binary64.wide := by decide

/-- `cvtsd2ss`: the precision of binary32 with the exponent range of
`binary64.wide`, which covers every binary64 value. -/
theorem Format.convWide_binary64_binary32 :
    Format.convWide .binary64 .binary32 = ⟨Format.binary64.wide.e, Format.binary32.p⟩ := by
  decide

/-- For an integer of magnitude below `2^64` (every `cvtsi2ss`/`cvtsi2sd`
source) the unbounded-exponent format of `ofInt` is `f.wide`, when `f.wide`
has at least 9 exponent bits (binary16 and wider). -/
theorem Format.intWide_of_lt (f : Format) (n : Int) (h : n.natAbs < 2 ^ 64)
    (hf : 9 ≤ f.wide.e) : f.intWide n = f.wide := by
  have hL : Nat.log2 n.natAbs < 64 := by
    rcases Nat.eq_zero_or_pos n.natAbs with h0 | h0
    · simp [h0]
    · exact (Nat.log2_lt (by omega)).2 h
  have h6 : Nat.log2 (Nat.log2 n.natAbs + 1) < 7 := (Nat.log2_lt (by omega)).2 (by omega)
  simp only [Format.intWide, Format.wide] at hf ⊢
  congr 1
  omega

theorem Format.intWide_binary32 (n : Int) (h : n.natAbs < 2 ^ 64) :
    Format.binary32.intWide n = Format.binary32.wide :=
  Format.intWide_of_lt _ n h (by decide)

theorem Format.intWide_binary64 (n : Int) (h : n.natAbs < 2 ^ 64) :
    Format.binary64.intWide n = Format.binary64.wide :=
  Format.intWide_of_lt _ n h (by decide)

/-! ## DAZ -/

namespace EnvOps

variable {f : Format}

theorem daz_of_not (env : Env) (h : env.daz = false) (a : Bits f) : daz env a = a := by
  simp [daz, h]

theorem daz_subnormal (env : Env) (h : env.daz = true) (a : Bits f) (ha : a.isSubnormal = true) :
    daz env a = encode (Value.zero a.sign) := by
  simp [daz, h, ha]

theorem daz_not_subnormal (env : Env) (a : Bits f) (ha : a.isSubnormal = false) :
    daz env a = a := by
  simp [daz, ha]

theorem daz_default (a : Bits f) : daz Env.default a = a := daz_of_not _ rfl a

/-! ## The default environment -/

theorem preFault_default (fl : Flags) : preFault Env.default fl = false := by
  simp [preFault, Env.default]

/-- Under the default environment, the rounded wrapper returns the masked
specification result. -/
theorem rounded_default {w : Format} (narrow : Bits f × Flags) (wide : Bits w × Flags) :
    rounded Env.default narrow wide = .ok narrow.1 narrow.2 := by
  obtain ⟨r, fl⟩ := narrow
  have := preFault_default fl
  simp only [Env.default] at this
  simp [rounded, this, Env.default]

theorem unrounded_default {α : Type} (r : α × Flags) :
    unrounded Env.default r = .ok r.1 r.2 := by
  obtain ⟨x, fl⟩ := r
  have := preFault_default fl
  simp only [Env.default] at this
  simp [unrounded, this, Env.default]

theorem mode_default : Env.default.mode = .nearestEven := rfl

theorem add_default (a b : Bits f) :
    add f Env.default a b = .ok (Spec.add f .nearestEven a b).1 (Spec.add f .nearestEven a b).2 := by
  simp only [add, daz_default, rounded_default, mode_default]
theorem sub_default (a b : Bits f) :
    sub f Env.default a b = .ok (Spec.sub f .nearestEven a b).1 (Spec.sub f .nearestEven a b).2 := by
  simp only [sub, daz_default, rounded_default, mode_default]
theorem mul_default (a b : Bits f) :
    mul f Env.default a b = .ok (Spec.mul f .nearestEven a b).1 (Spec.mul f .nearestEven a b).2 := by
  simp only [mul, daz_default, rounded_default, mode_default]
theorem div_default (a b : Bits f) :
    div f Env.default a b = .ok (Spec.div f .nearestEven a b).1 (Spec.div f .nearestEven a b).2 := by
  simp only [div, daz_default, rounded_default, mode_default]
theorem sqrt_default (a : Bits f) :
    sqrt f Env.default a = .ok (Spec.sqrt f .nearestEven a).1 (Spec.sqrt f .nearestEven a).2 := by
  simp only [sqrt, daz_default, rounded_default, mode_default]
theorem fma_default (x y z : Bits f) :
    fma f Env.default x y z =
      .ok (Spec.fma f .nearestEven x y z).1 (Spec.fma f .nearestEven x y z).2 := by
  simp only [fma, daz_default, rounded_default, mode_default]
theorem min_default (a b : Bits f) :
    min f Env.default a b = .ok (Spec.min f a b).1 (Spec.min f a b).2 := by
  simp only [min, daz_default, unrounded_default]
theorem max_default (a b : Bits f) :
    max f Env.default a b = .ok (Spec.max f a b).1 (Spec.max f a b).2 := by
  simp only [max, daz_default, unrounded_default]
theorem ucomi_default (a b : Bits f) :
    ucomi f Env.default a b = .ok (Spec.ucomi f a b).1 (Spec.ucomi f a b).2 := by
  simp only [ucomi, daz_default, unrounded_default]
theorem comi_default (a b : Bits f) :
    comi f Env.default a b = .ok (Spec.comi f a b).1 (Spec.comi f a b).2 := by
  simp only [comi, daz_default, unrounded_default]
theorem convert_default (src dst : Format) (a : Bits src) :
    convert src dst Env.default a =
      .ok (Spec.convert src dst .nearestEven a).1 (Spec.convert src dst .nearestEven a).2 := by
  simp only [convert, daz_default, rounded_default, mode_default]
theorem ofInt_default (n : Int) :
    ofInt f Env.default n = .ok (Spec.ofInt f .nearestEven n).1 (Spec.ofInt f .nearestEven n).2 := by
  simp only [ofInt, rounded_default, mode_default]
theorem cvtt_default (w : Nat) (a : Bits f) :
    cvtt f Env.default w a = .ok (Spec.cvtt f w a).1 (Spec.cvtt f w a).2 := by
  simp only [cvtt, daz_default, unrounded_default]

/-! ## FTZ -/

/-- With FTZ set and no pre-computation, overflow or underflow fault, a
tiny result is flushed to a zero of the result's sign, raising underflow
and precision on top of the pre-computation flags (unless precision is
unmasked, in which case the instruction faults with those flags). -/
theorem rounded_ftz {w : Format} (env : Env) (r : Bits f) (fl : Flags) (wide : Bits w × Flags)
    (hpre : preFault env fl = false) (hov : (fl.overflow && !env.masks.overflow) = false)
    (hftz : env.ftz = true) (hum : env.masks.underflow = true) (hpm : env.masks.precision = true)
    (htiny : tinyWide f wide.1 = true) :
    rounded env (r, fl) wide =
      .ok (encode (Value.zero r.sign)) (preFlags fl ||| { underflow := true, precision := true }) := by
  simp only [rounded, hpre, hov, hftz, hum, hpm, htiny]
  simp

/-- Without FTZ (and all exceptions masked) the result is the masked
specification result. -/
theorem rounded_masked_noftz {w : Format} (env : Env) (narrow : Bits f × Flags) (wide : Bits w × Flags)
    (hm : env.masks = ⟨true, true, true, true, true, true⟩) (hftz : env.ftz = false) :
    rounded env narrow wide = .ok narrow.1 narrow.2 := by
  obtain ⟨r, fl⟩ := narrow
  simp [rounded, preFault, hm, hftz]

end EnvOps

end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Flags
export X86Float.Flags (instLE le le_or_left le_or_right le_refl le_trans or_none)
end IEEEFloat.Flags
namespace IEEEFloat.Format
export X86Float.Format (convWide_binary32_binary64 convWide_binary64_binary32 intWide_binary32 intWide_binary64 intWide_of_lt)
end IEEEFloat.Format
-- END GENERATED METHOD ALIASES
