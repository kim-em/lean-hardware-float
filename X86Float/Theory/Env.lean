/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Env

open IEEEFloat

@[expose] public section

/-!
# Environment theorems

* Under the default environment every environment-aware operation is its
  masked specification (`EnvOps.*_default`).
* Sticky flags are monotone along a sequence of operations
  (`Env.update_flags_le`, `Env.updates_flags_le`).
* DAZ and FTZ act as stated (`EnvOps.daz_*`, `EnvOps.rounded_ftz`).
-/

namespace X86Float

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
    add f Env.default a b = .ok (Spec.add x86Policy f .nearestEven a b).1 (Spec.add x86Policy f .nearestEven a b).2 := by
  simp only [add, daz_default, rounded_default, mode_default]
theorem sub_default (a b : Bits f) :
    sub f Env.default a b = .ok (Spec.sub x86Policy f .nearestEven a b).1 (Spec.sub x86Policy f .nearestEven a b).2 := by
  simp only [sub, daz_default, rounded_default, mode_default]
theorem mul_default (a b : Bits f) :
    mul f Env.default a b = .ok (Spec.mul x86Policy f .nearestEven a b).1 (Spec.mul x86Policy f .nearestEven a b).2 := by
  simp only [mul, daz_default, rounded_default, mode_default]
theorem div_default (a b : Bits f) :
    div f Env.default a b = .ok (Spec.div x86Policy f .nearestEven a b).1 (Spec.div x86Policy f .nearestEven a b).2 := by
  simp only [div, daz_default, rounded_default, mode_default]
theorem sqrt_default (a : Bits f) :
    sqrt f Env.default a = .ok (Spec.sqrt x86Policy f .nearestEven a).1 (Spec.sqrt x86Policy f .nearestEven a).2 := by
  simp only [sqrt, daz_default, rounded_default, mode_default]
theorem fma_default (x y z : Bits f) :
    fma f Env.default x y z =
      .ok (Spec.fma x86Policy f .nearestEven x y z).1 (Spec.fma x86Policy f .nearestEven x y z).2 := by
  simp only [fma, daz_default, rounded_default, mode_default]
theorem min_default (a b : Bits f) :
    min f Env.default a b = .ok (SSE.min f a b).1 (SSE.min f a b).2 := by
  simp only [min, daz_default, unrounded_default]
theorem max_default (a b : Bits f) :
    max f Env.default a b = .ok (SSE.max f a b).1 (SSE.max f a b).2 := by
  simp only [max, daz_default, unrounded_default]
theorem ucomi_default (a b : Bits f) :
    ucomi f Env.default a b = .ok (Spec.compare x86Policy f false a b).1 (Spec.compare x86Policy f false a b).2 := by
  simp only [ucomi, daz_default, unrounded_default]
theorem comi_default (a b : Bits f) :
    comi f Env.default a b = .ok (Spec.compare x86Policy f true a b).1 (Spec.compare x86Policy f true a b).2 := by
  simp only [comi, daz_default, unrounded_default]
theorem convert_default (src dst : Format) (a : Bits src) :
    convert src dst Env.default a =
      .ok (Spec.convert x86Policy .nearestEven src dst a).1 (Spec.convert x86Policy .nearestEven src dst a).2 := by
  simp only [convert, daz_default, rounded_default, mode_default]
theorem ofInt_default (n : Int) :
    ofInt f Env.default n = .ok (Spec.ofInt x86Policy f .nearestEven n).1 (Spec.ofInt x86Policy f .nearestEven n).2 := by
  simp only [ofInt, rounded_default, mode_default]
theorem cvtt_default (w : Nat) (a : Bits f) :
    cvtt f Env.default w a = .ok (Spec.toInt x86Policy f .towardZero true w a).1 (Spec.toInt x86Policy f .towardZero true w a).2 := by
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

