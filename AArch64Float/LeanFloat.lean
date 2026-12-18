/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.LeanFloat
public import IEEEFloat.Core.LeanFloatCompare
public import IEEEFloat.Core.LeanFloatInt
public import AArch64Float.C.MinMax
public import AArch64Float.API.Basic
public import AArch64Float.Theory.Policy
public import AArch64Float.Theory.QuietNaN

@[expose] public section

/-!
# Lean core's `Float` and `Float32` against the A64 model

In the default environment (`FPCR = 0`: round to nearest even, no flushing,
no default NaN), core's model-defined arithmetic on `Float` and `Float32` is
the A64 scalar arithmetic of this library up to NaN canonicalisation
(`IEEEFloat.Core.canon`):

`(a + b).toBits.toBitVec = canon (AArch64Float.F64.add ⟨a.toBits⟩ ⟨b.toBits⟩).toBits`

and the same for `-`, `*`, `/`, `Float.sqrt` and `Float.fma` (`madd`).  On
raw encodings, `isNaN_add` and `add_eq_float` give the bit-level form.
-/

namespace AArch64Float

open IEEEFloat

private theorem selectNaN_coreCompatible (f : Format) [hf : f.IsWF] {ops : List (Bits f)} {a : Bits f}
    (ha : a ∈ ops) (hn : a.isNaN = true) :
    (selectNaN Env.default.dn ops).map (·.1.isNaN) = some true := by
  obtain ⟨r, hr⟩ := C.selectNaN_isSome (dn := Env.default.dn) ha hn
  rw [hr]
  simp only [Option.map_some]
  rw [C.isNaN_of_isQNaN (C.selectNaN_isQNaN hf.wf hr)]

/-- The A64 policy of the default environment is one core's model can match
on every well-formed format. -/
theorem aarch64Policy_coreCompatible (f : Format) [hf : f.IsWF] :
    (aarch64Policy Env.default).CoreCompatible f where
  flushInput := by
    show flushInput Env.default f = none
    unfold flushInput; split <;> rfl
  flushOutput := by
    show flushOutput Env.default f = none
    unfold flushOutput; split <;> rfl
  lawful := aarch64Policy_nan_lawful Env.default
  nan1 a h := selectNaN_coreCompatible f (List.mem_singleton_self a) h
  nan2 a b h := by
    cases ha : a.isNaN
    · exact selectNaN_coreCompatible f (a := b) (by simp) (by simpa [ha] using h)
    · exact selectNaN_coreCompatible f (a := a) (by simp) ha
  nan3 x y z h := by
    cases hx : x.isNaN
    · cases hy : y.isNaN
      · exact selectNaN_coreCompatible f (a := z) (by simp) (by simpa [hx, hy] using h)
      · exact selectNaN_coreCompatible f (a := y) (by simp) hy
    · exact selectNaN_coreCompatible f (a := x) (by simp) hx

namespace F64

theorem float_add (a b : Float) :
    (a + b).toBits.toBitVec = Core.canon (f := fmt) (add ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float64_add (aarch64Policy_coreCompatible _) a b

theorem isNaN_add (a b : F64) :
    (add a b).isNaN = Bits.isNaN (f := fmt) ((Float.ofBits a.bits) + (Float.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN64_add (aarch64Policy_coreCompatible _) a.toBits b.toBits

theorem add_eq_float (a b : F64) (h : Bits.isNaN (f := fmt) ((Float.ofBits a.bits) + (Float.ofBits b.bits)).toBits.toBitVec = false) :
    add a b = ⟨((Float.ofBits a.bits) + (Float.ofBits b.bits)).toBits⟩ :=
  F64.ext (Core.eq64_add (aarch64Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_sub (a b : Float) :
    (a - b).toBits.toBitVec = Core.canon (f := fmt) (sub ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float64_sub (aarch64Policy_coreCompatible _) a b

theorem isNaN_sub (a b : F64) :
    (sub a b).isNaN = Bits.isNaN (f := fmt) ((Float.ofBits a.bits) - (Float.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN64_sub (aarch64Policy_coreCompatible _) a.toBits b.toBits

theorem sub_eq_float (a b : F64) (h : Bits.isNaN (f := fmt) ((Float.ofBits a.bits) - (Float.ofBits b.bits)).toBits.toBitVec = false) :
    sub a b = ⟨((Float.ofBits a.bits) - (Float.ofBits b.bits)).toBits⟩ :=
  F64.ext (Core.eq64_sub (aarch64Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_mul (a b : Float) :
    (a * b).toBits.toBitVec = Core.canon (f := fmt) (mul ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float64_mul (aarch64Policy_coreCompatible _) a b

theorem isNaN_mul (a b : F64) :
    (mul a b).isNaN = Bits.isNaN (f := fmt) ((Float.ofBits a.bits) * (Float.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN64_mul (aarch64Policy_coreCompatible _) a.toBits b.toBits

theorem mul_eq_float (a b : F64) (h : Bits.isNaN (f := fmt) ((Float.ofBits a.bits) * (Float.ofBits b.bits)).toBits.toBitVec = false) :
    mul a b = ⟨((Float.ofBits a.bits) * (Float.ofBits b.bits)).toBits⟩ :=
  F64.ext (Core.eq64_mul (aarch64Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_div (a b : Float) :
    (a / b).toBits.toBitVec = Core.canon (f := fmt) (div ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float64_div (aarch64Policy_coreCompatible _) a b

theorem isNaN_div (a b : F64) :
    (div a b).isNaN = Bits.isNaN (f := fmt) ((Float.ofBits a.bits) / (Float.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN64_div (aarch64Policy_coreCompatible _) a.toBits b.toBits

theorem div_eq_float (a b : F64) (h : Bits.isNaN (f := fmt) ((Float.ofBits a.bits) / (Float.ofBits b.bits)).toBits.toBitVec = false) :
    div a b = ⟨((Float.ofBits a.bits) / (Float.ofBits b.bits)).toBits⟩ :=
  F64.ext (Core.eq64_div (aarch64Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_sqrt (a : Float) :
    (Float.sqrt a).toBits.toBitVec = Core.canon (f := fmt) (sqrt ⟨a.toBits⟩).toBits :=
  Core.float64_sqrt (aarch64Policy_coreCompatible _) a

theorem isNaN_sqrt (a : F64) :
    (sqrt a).isNaN = Bits.isNaN (f := fmt) (Float.sqrt (Float.ofBits a.bits)).toBits.toBitVec :=
  Core.isNaN64_sqrt (aarch64Policy_coreCompatible _) a.toBits

theorem sqrt_eq_float (a : F64) (h : Bits.isNaN (f := fmt) (Float.sqrt (Float.ofBits a.bits)).toBits.toBitVec = false) :
    sqrt a = ⟨(Float.sqrt (Float.ofBits a.bits)).toBits⟩ :=
  F64.ext (Core.eq64_sqrt (aarch64Policy_coreCompatible _) a.toBits h)

theorem float_madd (a b c : Float) :
    (Float.fma a b c).toBits.toBitVec = Core.canon (f := fmt) (madd ⟨a.toBits⟩ ⟨b.toBits⟩ ⟨c.toBits⟩).toBits :=
  Core.float64_fma (aarch64Policy_coreCompatible _) a b c

theorem isNaN_madd (a b c : F64) :
    (madd a b c).isNaN = Bits.isNaN (f := fmt) (Float.fma (Float.ofBits a.bits) (Float.ofBits b.bits) (Float.ofBits c.bits)).toBits.toBitVec :=
  Core.isNaN64_fma (aarch64Policy_coreCompatible _) a.toBits b.toBits c.toBits

theorem madd_eq_float (a b c : F64) (h : Bits.isNaN (f := fmt) (Float.fma (Float.ofBits a.bits) (Float.ofBits b.bits) (Float.ofBits c.bits)).toBits.toBitVec = false) :
    madd a b c = ⟨(Float.fma (Float.ofBits a.bits) (Float.ofBits b.bits) (Float.ofBits c.bits)).toBits⟩ :=
  F64.ext (Core.eq64_fma (aarch64Policy_coreCompatible _) a.toBits b.toBits c.toBits h)

end F64

namespace F32

theorem float_add (a b : Float32) :
    (a + b).toBits.toBitVec = Core.canon (f := fmt) (add ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float32_add (aarch64Policy_coreCompatible _) a b

theorem isNaN_add (a b : F32) :
    (add a b).isNaN = Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) + (Float32.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN32_add (aarch64Policy_coreCompatible _) a.toBits b.toBits

theorem add_eq_float (a b : F32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) + (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    add a b = ⟨((Float32.ofBits a.bits) + (Float32.ofBits b.bits)).toBits⟩ :=
  F32.ext (Core.eq32_add (aarch64Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_sub (a b : Float32) :
    (a - b).toBits.toBitVec = Core.canon (f := fmt) (sub ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float32_sub (aarch64Policy_coreCompatible _) a b

theorem isNaN_sub (a b : F32) :
    (sub a b).isNaN = Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) - (Float32.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN32_sub (aarch64Policy_coreCompatible _) a.toBits b.toBits

theorem sub_eq_float (a b : F32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) - (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    sub a b = ⟨((Float32.ofBits a.bits) - (Float32.ofBits b.bits)).toBits⟩ :=
  F32.ext (Core.eq32_sub (aarch64Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_mul (a b : Float32) :
    (a * b).toBits.toBitVec = Core.canon (f := fmt) (mul ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float32_mul (aarch64Policy_coreCompatible _) a b

theorem isNaN_mul (a b : F32) :
    (mul a b).isNaN = Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) * (Float32.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN32_mul (aarch64Policy_coreCompatible _) a.toBits b.toBits

theorem mul_eq_float (a b : F32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) * (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    mul a b = ⟨((Float32.ofBits a.bits) * (Float32.ofBits b.bits)).toBits⟩ :=
  F32.ext (Core.eq32_mul (aarch64Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_div (a b : Float32) :
    (a / b).toBits.toBitVec = Core.canon (f := fmt) (div ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float32_div (aarch64Policy_coreCompatible _) a b

theorem isNaN_div (a b : F32) :
    (div a b).isNaN = Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) / (Float32.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN32_div (aarch64Policy_coreCompatible _) a.toBits b.toBits

theorem div_eq_float (a b : F32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) / (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    div a b = ⟨((Float32.ofBits a.bits) / (Float32.ofBits b.bits)).toBits⟩ :=
  F32.ext (Core.eq32_div (aarch64Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_sqrt (a : Float32) :
    (Float32.sqrt a).toBits.toBitVec = Core.canon (f := fmt) (sqrt ⟨a.toBits⟩).toBits :=
  Core.float32_sqrt (aarch64Policy_coreCompatible _) a

theorem isNaN_sqrt (a : F32) :
    (sqrt a).isNaN = Bits.isNaN (f := fmt) (Float32.sqrt (Float32.ofBits a.bits)).toBits.toBitVec :=
  Core.isNaN32_sqrt (aarch64Policy_coreCompatible _) a.toBits

theorem sqrt_eq_float (a : F32) (h : Bits.isNaN (f := fmt) (Float32.sqrt (Float32.ofBits a.bits)).toBits.toBitVec = false) :
    sqrt a = ⟨(Float32.sqrt (Float32.ofBits a.bits)).toBits⟩ :=
  F32.ext (Core.eq32_sqrt (aarch64Policy_coreCompatible _) a.toBits h)

theorem float_madd (a b c : Float32) :
    (Float32.fma a b c).toBits.toBitVec = Core.canon (f := fmt) (madd ⟨a.toBits⟩ ⟨b.toBits⟩ ⟨c.toBits⟩).toBits :=
  Core.float32_fma (aarch64Policy_coreCompatible _) a b c

theorem isNaN_madd (a b c : F32) :
    (madd a b c).isNaN = Bits.isNaN (f := fmt) (Float32.fma (Float32.ofBits a.bits) (Float32.ofBits b.bits) (Float32.ofBits c.bits)).toBits.toBitVec :=
  Core.isNaN32_fma (aarch64Policy_coreCompatible _) a.toBits b.toBits c.toBits

theorem madd_eq_float (a b c : F32) (h : Bits.isNaN (f := fmt) (Float32.fma (Float32.ofBits a.bits) (Float32.ofBits b.bits) (Float32.ofBits c.bits)).toBits.toBitVec = false) :
    madd a b c = ⟨(Float32.fma (Float32.ofBits a.bits) (Float32.ofBits b.bits) (Float32.ofBits c.bits)).toBits⟩ :=
  F32.ext (Core.eq32_fma (aarch64Policy_coreCompatible _) a.toBits b.toBits c.toBits h)

end F32





-- generated: comparisons, sign operations, minimum and maximum, conversions

/-- The A64 policy of the default environment saturates its float-to-integer conversions. -/
theorem aarch64Policy_saturatingInt (f : Format) : (aarch64Policy Env.default).SaturatingInt f :=
  fun _ _ _ => rfl

section
variable {f : Format}

/-- `FPMin` of two numbers is the IEEE `minimum` selection. -/
theorem minMaxSel_fmin {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    IEEEFloat.Spec.minMaxSel f false a b = IEEEFloat.C.fmin a b := by
  unfold IEEEFloat.Spec.minMaxSel IEEEFloat.C.fmin
  simp only [ha, hb, Bool.and_self, Bool.false_eq_true, ite_false]
  by_cases hz : (a.isZero && b.isZero) = true
  · rw [ite_eq_left hz, ite_eq_left hz]
    simp only [Bool.and_eq_true] at hz
    obtain ⟨s, hsa⟩ := C.zero_of_isZero hz.1
    obtain ⟨t, htb⟩ := C.zero_of_isZero hz.2
    rw [C.sign_of_decode hsa, C.eq_zero_of_decode hsa, C.eq_zero_of_decode htb, C.zero_or_zero]
    cases s <;> rfl
  · rw [ite_eq_right hz, ite_eq_right hz]
    cases Spec.cmp f a b <;> rfl

/-- `FPMax` of two numbers is the IEEE `maximum` selection. -/
theorem minMaxSel_fmax (hf : f.WF) {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    IEEEFloat.Spec.minMaxSel f true a b = IEEEFloat.C.fmax a b := by
  unfold IEEEFloat.Spec.minMaxSel IEEEFloat.C.fmax
  simp only [ha, hb, Bool.and_self, Bool.false_eq_true, ite_false]
  by_cases hz : (a.isZero && b.isZero) = true
  · rw [ite_eq_left hz, ite_eq_left hz]
    simp only [Bool.and_eq_true] at hz
    obtain ⟨s, hsa⟩ := C.zero_of_isZero hz.1
    obtain ⟨t, htb⟩ := C.zero_of_isZero hz.2
    rw [C.sign_of_decode hsa, C.eq_zero_of_decode hsa, C.eq_zero_of_decode htb, C.zero_and_zero]
    cases s <;> rfl
  · rw [ite_eq_right hz, ite_eq_right hz]
    have hz' : ¬((decode a).isZero = true ∧ (decode b).isZero = true) := by
      simpa [Bits.isZero] using hz
    cases hc : Spec.cmp f a b
    · rfl
    · exact (C.eq_of_cmp_eq hf ha hb hc hz').symm
    · rfl
    · exact absurd hc (C.cmp_ne_unordered ha hb)

theorem nan2_none {f : Format} [hf : f.IsWF] {a b : Bits f}
    (h : (aarch64Policy Env.default).nan.nan2 a b = none) : a.isNaN = false ∧ b.isNaN = false := by
  have := (aarch64Policy_coreCompatible f).nan2 a b
  rw [h] at this
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp_all

/-- In the default environment, `fmin`/`fmax` have the bits of IEEE `minimum`/`maximum`. -/
theorem fminmax_fst [hf : f.IsWF] (max : Bool) (a b : Bits f) :
    (Spec.minMax f Env.default max a b).1 =
      (IEEEFloat.Spec.minMax754 (aarch64Policy Env.default) f max a b).1 := by
  have hP := aarch64Policy_coreCompatible f
  simp only [Spec.minMax, IEEEFloat.Spec.minMax754, Policy.unpack2, hP.flushInput]
  cases hn : (aarch64Policy Env.default).nan.nan2 a b with
  | some r => rfl
  | none =>
    obtain ⟨ha, hb⟩ := nan2_none hn
    simp only
    cases max
    · rw [(C.minMaxCore_min hf.wf Env.default hP.flushOutput ha hb).1, minMaxSel_fmin ha hb]
    · rw [(C.minMaxCore_max hf.wf Env.default hP.flushOutput ha hb).1, minMaxSel_fmax hf.wf ha hb]

theorem canon_of_agree [hf : f.IsWF] {e x : Bits f} (h : IEEEFloat.C.Agree e x) :
    Core.canon e = Core.canon x := by
  cases hx : x.isNaN
  · rw [h.2 hx]
  · rw [Core.canon_of_isNaN hx, Core.canon_of_isNaN (h.1.trans hx)]

/-- IEEE `minimumNumber`/`maximumNumber` are C `fmin`/`fmax` up to NaN canonicalisation. -/
theorem minMaxNumber754_canon [hf : f.IsWF] (max : Bool) (a b : Bits f) :
    Core.canon (IEEEFloat.Spec.minMaxNumber754 (aarch64Policy Env.default) f max a b).1 =
      Core.canon (bif max then IEEEFloat.C.fmax a b else IEEEFloat.C.fmin a b) := by
  have hP := aarch64Policy_coreCompatible f
  unfold IEEEFloat.Spec.minMaxNumber754 Policy.unpack2
  rw [hP.flushInput]
  simp only
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
  · cases max
    · rw [minMaxSel_fmin ha hb]; rfl
    · rw [minMaxSel_fmax hf.wf ha hb]; rfl
  · cases max <;> simp [IEEEFloat.C.fmin, IEEEFloat.C.fmax, ha, hb]
  · cases max <;> simp [IEEEFloat.C.fmin, IEEEFloat.C.fmax, ha, hb]
  · obtain ⟨r, hr, hrn⟩ := Core.nan2_result hP (a := a) (b := b) (by simp [ha])
    rw [hr]
    simp only
    rw [Core.canon_of_isNaN hrn]
    have hq : (Bits.quiet a).isNaN = true := Bits.isNaN_quiet hf.wf ha
    cases max <;> simp only [IEEEFloat.C.fmin, IEEEFloat.C.fmax, ha, hb, Bool.and_self, ite_true,
      Bool.cond_true, Bool.cond_false] <;> rw [Core.canon_of_isNaN hq]

/-- In the default environment, on operands that are not signalling NaNs, `fminnm`/`fmaxnm` are
IEEE `minimumNumber`/`maximumNumber` up to NaN canonicalisation. -/
theorem fminmaxnm_canon [hf : f.IsWF] (max : Bool) {a b : Bits f} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false) :
    Core.canon (Spec.minMaxNum f Env.default max a b).1 =
      Core.canon (IEEEFloat.Spec.minMaxNumber754 (aarch64Policy Env.default) f max a b).1 := by
  have hP := aarch64Policy_coreCompatible f
  rw [minMaxNumber754_canon]
  cases max
  · exact canon_of_agree (C.fminnm_agree hf.wf Env.default hP.flushInput hP.flushOutput ha hb)
  · exact canon_of_agree (C.fmaxnm_agree hf.wf Env.default hP.flushInput hP.flushOutput ha hb)

end

namespace F64

/-! ### Comparisons and sign operations -/

theorem float_lt (a b : Float) : a.lt b = lt ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.float64_lt (aarch64Policy_coreCompatible _).flushInput a b

theorem lt_eq_float (a b : F64) : lt a b = (Float.ofBits a.bits).lt (Float.ofBits b.bits) :=
  Core.ofBits64_lt (aarch64Policy_coreCompatible _).flushInput a.toBits b.toBits

theorem float_le (a b : Float) : a.le b = le ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.float64_le (aarch64Policy_coreCompatible _).flushInput a b

theorem le_eq_float (a b : F64) : le a b = (Float.ofBits a.bits).le (Float.ofBits b.bits) :=
  Core.ofBits64_le (aarch64Policy_coreCompatible _).flushInput a.toBits b.toBits

theorem float_beq (a b : Float) : a.beq b = eq ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.float64_beq (aarch64Policy_coreCompatible _).flushInput a b

theorem eq_eq_float (a b : F64) : eq a b = (Float.ofBits a.bits).beq (Float.ofBits b.bits) :=
  Core.ofBits64_beq (aarch64Policy_coreCompatible _).flushInput a.toBits b.toBits

theorem float_neg (a : Float) : (-a).toBits.toBitVec = Core.canon (f := fmt) (F64.mk a.toBits).neg.toBits :=
  Core.float64_neg a

theorem isNaN_neg (a : F64) :
    a.neg.isNaN = Bits.isNaN (f := fmt) (-(Float.ofBits a.bits)).toBits.toBitVec := Core.isNaN64_neg a.toBits

theorem neg_eq_float (a : F64) (h : Bits.isNaN (f := fmt) (-(Float.ofBits a.bits)).toBits.toBitVec = false) :
    a.neg = ⟨(-(Float.ofBits a.bits)).toBits⟩ :=
  F64.ext (Core.eq64_neg a.toBits h)

theorem float_abs (a : Float) : (Float.abs a).toBits.toBitVec = Core.canon (f := fmt) (F64.mk a.toBits).abs.toBits :=
  Core.float64_abs a

theorem isNaN_abs (a : F64) :
    a.abs.isNaN = Bits.isNaN (f := fmt) (Float.abs (Float.ofBits a.bits)).toBits.toBitVec := Core.isNaN64_abs a.toBits

theorem abs_eq_float (a : F64) (h : Bits.isNaN (f := fmt) (Float.abs (Float.ofBits a.bits)).toBits.toBitVec = false) :
    a.abs = ⟨(Float.abs (Float.ofBits a.bits)).toBits⟩ :=
  F64.ext (Core.eq64_abs a.toBits h)

/-! ### `minimum`/`maximum` are `fmin`/`fmax`; the `…Number` forms are `fminnm`/`fmaxnm` without signalling NaNs -/

theorem float_minimum (a b : Float) :
    (Float.minimum a b).toBits.toBitVec = Core.canon (f := fmt) (min ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float64_minimum (aarch64Policy_coreCompatible _)]
  exact congrArg Core.canon (fminmax_fst false _ _).symm

theorem isNaN_min (a b : F64) :
    (min a b).isNaN = Bits.isNaN (f := fmt) (Float.minimum (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits.toBitVec := by
  exact (congrArg (Bits.isNaN (f := fmt)) (fminmax_fst (f := fmt) false a.toBits b.toBits)).trans
    (Core.isNaN64_minimum (aarch64Policy_coreCompatible _) a.toBits b.toBits)

theorem min_eq_float (a b : F64)
    (h : Bits.isNaN (f := fmt) (Float.minimum (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits.toBitVec = false) :
    min a b = ⟨(Float.minimum (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits⟩ := by
  exact F64.ext ((fminmax_fst (f := fmt) false a.toBits b.toBits).trans
    (Core.eq64_minimum (aarch64Policy_coreCompatible _) a.toBits b.toBits h))

theorem float_maximum (a b : Float) :
    (Float.maximum a b).toBits.toBitVec = Core.canon (f := fmt) (max ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float64_maximum (aarch64Policy_coreCompatible _)]
  exact congrArg Core.canon (fminmax_fst true _ _).symm

theorem isNaN_max (a b : F64) :
    (max a b).isNaN = Bits.isNaN (f := fmt) (Float.maximum (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits.toBitVec := by
  exact (congrArg (Bits.isNaN (f := fmt)) (fminmax_fst (f := fmt) true a.toBits b.toBits)).trans
    (Core.isNaN64_maximum (aarch64Policy_coreCompatible _) a.toBits b.toBits)

theorem max_eq_float (a b : F64)
    (h : Bits.isNaN (f := fmt) (Float.maximum (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits.toBitVec = false) :
    max a b = ⟨(Float.maximum (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits⟩ := by
  exact F64.ext ((fminmax_fst (f := fmt) true a.toBits b.toBits).trans
    (Core.eq64_maximum (aarch64Policy_coreCompatible _) a.toBits b.toBits h))

theorem float_minimumNumber (a b : Float) :
    (Float.minimumNumber a b).toBits.toBitVec = Core.canon (f := fmt) (minnm ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float64_minimumNumber (aarch64Policy_coreCompatible _)]
  exact (fminmaxnm_canon false (Core.float64_isSNaN a) (Core.float64_isSNaN b)).symm

theorem isNaN_minnm {a b : F64} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false) :
    (minnm a b).isNaN = Bits.isNaN (f := fmt) (Float.minimumNumber (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits.toBitVec := by
  have h1 := congrArg (Bits.isNaN (f := fmt)) (fminmaxnm_canon (f := fmt) false ha hb)
  rw [Core.isNaN_canon, Core.isNaN_canon] at h1
  exact h1.trans (Core.isNaN64_minimumNumber (aarch64Policy_coreCompatible _) a.toBits b.toBits)

theorem minnm_eq_float {a b : F64} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false)
    (h : Bits.isNaN (f := fmt) (Float.minimumNumber (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits.toBitVec = false) :
    minnm a b = ⟨(Float.minimumNumber (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits⟩ := by
  have e := Core.eq64_minimumNumber (aarch64Policy_coreCompatible _) a.toBits b.toBits h
  have hs : (IEEEFloat.Spec.minimumNumber (aarch64Policy Env.default) fmt a.toBits b.toBits).1.isNaN = false := by
    rw [e]; exact h
  have hm : Bits.isNaN (f := fmt) (minnm a b).toBits = false := (isNaN_minnm ha hb).trans h
  exact F64.ext ((Core.canon_of_not_isNaN hm).symm.trans
    ((fminmaxnm_canon (f := fmt) false ha hb).trans ((Core.canon_of_not_isNaN hs).trans e)))

theorem float_maximumNumber (a b : Float) :
    (Float.maximumNumber a b).toBits.toBitVec = Core.canon (f := fmt) (maxnm ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float64_maximumNumber (aarch64Policy_coreCompatible _)]
  exact (fminmaxnm_canon true (Core.float64_isSNaN a) (Core.float64_isSNaN b)).symm

theorem isNaN_maxnm {a b : F64} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false) :
    (maxnm a b).isNaN = Bits.isNaN (f := fmt) (Float.maximumNumber (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits.toBitVec := by
  have h1 := congrArg (Bits.isNaN (f := fmt)) (fminmaxnm_canon (f := fmt) true ha hb)
  rw [Core.isNaN_canon, Core.isNaN_canon] at h1
  exact h1.trans (Core.isNaN64_maximumNumber (aarch64Policy_coreCompatible _) a.toBits b.toBits)

theorem maxnm_eq_float {a b : F64} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false)
    (h : Bits.isNaN (f := fmt) (Float.maximumNumber (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits.toBitVec = false) :
    maxnm a b = ⟨(Float.maximumNumber (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits⟩ := by
  have e := Core.eq64_maximumNumber (aarch64Policy_coreCompatible _) a.toBits b.toBits h
  have hs : (IEEEFloat.Spec.maximumNumber (aarch64Policy Env.default) fmt a.toBits b.toBits).1.isNaN = false := by
    rw [e]; exact h
  have hm : Bits.isNaN (f := fmt) (maxnm a b).toBits = false := (isNaN_maxnm ha hb).trans h
  exact F64.ext ((Core.canon_of_not_isNaN hm).symm.trans
    ((fminmaxnm_canon (f := fmt) true ha hb).trans ((Core.canon_of_not_isNaN hs).trans e)))

/-! ### Integer conversions -/

theorem float_toUInt32 (a : Float) : a.toUInt32 = cvtzu32 ⟨a.toBits⟩ :=
  UInt32.toBitVec_inj.1 <| Core.float64_toUInt32 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a

theorem cvtzu32_eq_float (a : F64) : cvtzu32 a = (Float.ofBits a.bits).toUInt32 :=
  UInt32.toBitVec_inj.1 <| Core.ofBits64_toUInt32 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a.toBits

theorem uint32_toFloat (n : UInt32) : F64.mk n.toFloat.toBits = ofUInt32 n :=
  F64.ext (Core.ofUInt32_toFloat (aarch64Policy_coreCompatible _).flushOutput n)

/-- The model's `toInt32` is `cvtzs32` (the signed conversions of `Float` itself are in
`AArch64Float.LeanFloatSInt`). -/
theorem model_toInt32 (a : Float) : a.toModel.toInt32 = cvtzs32 ⟨a.toBits⟩ :=
  Int32.toBitVec_inj.1 <| Core.model64_toInt32 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a

theorem cvtzs32_eq_model (a : F64) : cvtzs32 a = (Float.ofBits a.bits).toModel.toInt32 :=
  Int32.toBitVec_inj.1 <| Core.modelOfBits64_toInt32 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a.toBits

theorem model_ofInt32 (n : Int32) : F64.mk (Float.Model.ofInt32 n).toBits = ofInt32 n :=
  F64.ext (Core.model64_ofInt32 (aarch64Policy_coreCompatible _).flushOutput n)

theorem float_toUInt64 (a : Float) : a.toUInt64 = cvtzu64 ⟨a.toBits⟩ :=
  UInt64.toBitVec_inj.1 <| Core.float64_toUInt64 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a

theorem cvtzu64_eq_float (a : F64) : cvtzu64 a = (Float.ofBits a.bits).toUInt64 :=
  UInt64.toBitVec_inj.1 <| Core.ofBits64_toUInt64 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a.toBits

theorem uint64_toFloat (n : UInt64) : F64.mk n.toFloat.toBits = ofUInt64 n :=
  F64.ext (Core.ofUInt64_toFloat (aarch64Policy_coreCompatible _).flushOutput n)

/-- The model's `toInt64` is `cvtzs64` (the signed conversions of `Float` itself are in
`AArch64Float.LeanFloatSInt`). -/
theorem model_toInt64 (a : Float) : a.toModel.toInt64 = cvtzs64 ⟨a.toBits⟩ :=
  Int64.toBitVec_inj.1 <| Core.model64_toInt64 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a

theorem cvtzs64_eq_model (a : F64) : cvtzs64 a = (Float.ofBits a.bits).toModel.toInt64 :=
  Int64.toBitVec_inj.1 <| Core.modelOfBits64_toInt64 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a.toBits

theorem model_ofInt64 (n : Int64) : F64.mk (Float.Model.ofInt64 n).toBits = ofInt64 n :=
  F64.ext (Core.model64_ofInt64 (aarch64Policy_coreCompatible _).flushOutput n)

end F64

namespace F32

/-! ### Comparisons and sign operations -/

theorem float_lt (a b : Float32) : a.lt b = lt ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.float32_lt (aarch64Policy_coreCompatible _).flushInput a b

theorem lt_eq_float (a b : F32) : lt a b = (Float32.ofBits a.bits).lt (Float32.ofBits b.bits) :=
  Core.ofBits32_lt (aarch64Policy_coreCompatible _).flushInput a.toBits b.toBits

theorem float_le (a b : Float32) : a.le b = le ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.float32_le (aarch64Policy_coreCompatible _).flushInput a b

theorem le_eq_float (a b : F32) : le a b = (Float32.ofBits a.bits).le (Float32.ofBits b.bits) :=
  Core.ofBits32_le (aarch64Policy_coreCompatible _).flushInput a.toBits b.toBits

theorem float_beq (a b : Float32) : a.beq b = eq ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.float32_beq (aarch64Policy_coreCompatible _).flushInput a b

theorem eq_eq_float (a b : F32) : eq a b = (Float32.ofBits a.bits).beq (Float32.ofBits b.bits) :=
  Core.ofBits32_beq (aarch64Policy_coreCompatible _).flushInput a.toBits b.toBits

theorem float_neg (a : Float32) : (-a).toBits.toBitVec = Core.canon (f := fmt) (F32.mk a.toBits).neg.toBits :=
  Core.float32_neg a

theorem isNaN_neg (a : F32) :
    a.neg.isNaN = Bits.isNaN (f := fmt) (-(Float32.ofBits a.bits)).toBits.toBitVec := Core.isNaN32_neg a.toBits

theorem neg_eq_float (a : F32) (h : Bits.isNaN (f := fmt) (-(Float32.ofBits a.bits)).toBits.toBitVec = false) :
    a.neg = ⟨(-(Float32.ofBits a.bits)).toBits⟩ :=
  F32.ext (Core.eq32_neg a.toBits h)

theorem float_abs (a : Float32) : (Float32.abs a).toBits.toBitVec = Core.canon (f := fmt) (F32.mk a.toBits).abs.toBits :=
  Core.float32_abs a

theorem isNaN_abs (a : F32) :
    a.abs.isNaN = Bits.isNaN (f := fmt) (Float32.abs (Float32.ofBits a.bits)).toBits.toBitVec := Core.isNaN32_abs a.toBits

theorem abs_eq_float (a : F32) (h : Bits.isNaN (f := fmt) (Float32.abs (Float32.ofBits a.bits)).toBits.toBitVec = false) :
    a.abs = ⟨(Float32.abs (Float32.ofBits a.bits)).toBits⟩ :=
  F32.ext (Core.eq32_abs a.toBits h)

/-! ### `minimum`/`maximum` are `fmin`/`fmax`; the `…Number` forms are `fminnm`/`fmaxnm` without signalling NaNs -/

theorem float_minimum (a b : Float32) :
    (Float32.minimum a b).toBits.toBitVec = Core.canon (f := fmt) (min ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float32_minimum (aarch64Policy_coreCompatible _)]
  exact congrArg Core.canon (fminmax_fst false _ _).symm

theorem isNaN_min (a b : F32) :
    (min a b).isNaN = Bits.isNaN (f := fmt) (Float32.minimum (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits.toBitVec := by
  exact (congrArg (Bits.isNaN (f := fmt)) (fminmax_fst (f := fmt) false a.toBits b.toBits)).trans
    (Core.isNaN32_minimum (aarch64Policy_coreCompatible _) a.toBits b.toBits)

theorem min_eq_float (a b : F32)
    (h : Bits.isNaN (f := fmt) (Float32.minimum (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    min a b = ⟨(Float32.minimum (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits⟩ := by
  exact F32.ext ((fminmax_fst (f := fmt) false a.toBits b.toBits).trans
    (Core.eq32_minimum (aarch64Policy_coreCompatible _) a.toBits b.toBits h))

theorem float_maximum (a b : Float32) :
    (Float32.maximum a b).toBits.toBitVec = Core.canon (f := fmt) (max ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float32_maximum (aarch64Policy_coreCompatible _)]
  exact congrArg Core.canon (fminmax_fst true _ _).symm

theorem isNaN_max (a b : F32) :
    (max a b).isNaN = Bits.isNaN (f := fmt) (Float32.maximum (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits.toBitVec := by
  exact (congrArg (Bits.isNaN (f := fmt)) (fminmax_fst (f := fmt) true a.toBits b.toBits)).trans
    (Core.isNaN32_maximum (aarch64Policy_coreCompatible _) a.toBits b.toBits)

theorem max_eq_float (a b : F32)
    (h : Bits.isNaN (f := fmt) (Float32.maximum (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    max a b = ⟨(Float32.maximum (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits⟩ := by
  exact F32.ext ((fminmax_fst (f := fmt) true a.toBits b.toBits).trans
    (Core.eq32_maximum (aarch64Policy_coreCompatible _) a.toBits b.toBits h))

theorem float_minimumNumber (a b : Float32) :
    (Float32.minimumNumber a b).toBits.toBitVec = Core.canon (f := fmt) (minnm ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float32_minimumNumber (aarch64Policy_coreCompatible _)]
  exact (fminmaxnm_canon false (Core.float32_isSNaN a) (Core.float32_isSNaN b)).symm

theorem isNaN_minnm {a b : F32} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false) :
    (minnm a b).isNaN = Bits.isNaN (f := fmt) (Float32.minimumNumber (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits.toBitVec := by
  have h1 := congrArg (Bits.isNaN (f := fmt)) (fminmaxnm_canon (f := fmt) false ha hb)
  rw [Core.isNaN_canon, Core.isNaN_canon] at h1
  exact h1.trans (Core.isNaN32_minimumNumber (aarch64Policy_coreCompatible _) a.toBits b.toBits)

theorem minnm_eq_float {a b : F32} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false)
    (h : Bits.isNaN (f := fmt) (Float32.minimumNumber (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    minnm a b = ⟨(Float32.minimumNumber (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits⟩ := by
  have e := Core.eq32_minimumNumber (aarch64Policy_coreCompatible _) a.toBits b.toBits h
  have hs : (IEEEFloat.Spec.minimumNumber (aarch64Policy Env.default) fmt a.toBits b.toBits).1.isNaN = false := by
    rw [e]; exact h
  have hm : Bits.isNaN (f := fmt) (minnm a b).toBits = false := (isNaN_minnm ha hb).trans h
  exact F32.ext ((Core.canon_of_not_isNaN hm).symm.trans
    ((fminmaxnm_canon (f := fmt) false ha hb).trans ((Core.canon_of_not_isNaN hs).trans e)))

theorem float_maximumNumber (a b : Float32) :
    (Float32.maximumNumber a b).toBits.toBitVec = Core.canon (f := fmt) (maxnm ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float32_maximumNumber (aarch64Policy_coreCompatible _)]
  exact (fminmaxnm_canon true (Core.float32_isSNaN a) (Core.float32_isSNaN b)).symm

theorem isNaN_maxnm {a b : F32} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false) :
    (maxnm a b).isNaN = Bits.isNaN (f := fmt) (Float32.maximumNumber (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits.toBitVec := by
  have h1 := congrArg (Bits.isNaN (f := fmt)) (fminmaxnm_canon (f := fmt) true ha hb)
  rw [Core.isNaN_canon, Core.isNaN_canon] at h1
  exact h1.trans (Core.isNaN32_maximumNumber (aarch64Policy_coreCompatible _) a.toBits b.toBits)

theorem maxnm_eq_float {a b : F32} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false)
    (h : Bits.isNaN (f := fmt) (Float32.maximumNumber (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    maxnm a b = ⟨(Float32.maximumNumber (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits⟩ := by
  have e := Core.eq32_maximumNumber (aarch64Policy_coreCompatible _) a.toBits b.toBits h
  have hs : (IEEEFloat.Spec.maximumNumber (aarch64Policy Env.default) fmt a.toBits b.toBits).1.isNaN = false := by
    rw [e]; exact h
  have hm : Bits.isNaN (f := fmt) (maxnm a b).toBits = false := (isNaN_maxnm ha hb).trans h
  exact F32.ext ((Core.canon_of_not_isNaN hm).symm.trans
    ((fminmaxnm_canon (f := fmt) true ha hb).trans ((Core.canon_of_not_isNaN hs).trans e)))

/-! ### Integer conversions -/

theorem float_toUInt32 (a : Float32) : a.toUInt32 = cvtzu32 ⟨a.toBits⟩ :=
  UInt32.toBitVec_inj.1 <| Core.float32_toUInt32 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a

theorem cvtzu32_eq_float (a : F32) : cvtzu32 a = (Float32.ofBits a.bits).toUInt32 :=
  UInt32.toBitVec_inj.1 <| Core.ofBits32_toUInt32 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a.toBits

theorem uint32_toFloat32 (n : UInt32) : F32.mk n.toFloat32.toBits = ofUInt32 n :=
  F32.ext (Core.ofUInt32_toFloat32 (aarch64Policy_coreCompatible _).flushOutput n)

/-- The model's `toInt32` is `cvtzs32` (the signed conversions of `Float32` itself are in
`AArch64Float.LeanFloatSInt`). -/
theorem model_toInt32 (a : Float32) : a.toModel.toInt32 = cvtzs32 ⟨a.toBits⟩ :=
  Int32.toBitVec_inj.1 <| Core.model32_toInt32 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a

theorem cvtzs32_eq_model (a : F32) : cvtzs32 a = (Float32.ofBits a.bits).toModel.toInt32 :=
  Int32.toBitVec_inj.1 <| Core.modelOfBits32_toInt32 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a.toBits

theorem model_ofInt32 (n : Int32) : F32.mk (Float32.Model.ofInt32 n).toBits = ofInt32 n :=
  F32.ext (Core.model32_ofInt32 (aarch64Policy_coreCompatible _).flushOutput n)

theorem float_toUInt64 (a : Float32) : a.toUInt64 = cvtzu64 ⟨a.toBits⟩ :=
  UInt64.toBitVec_inj.1 <| Core.float32_toUInt64 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a

theorem cvtzu64_eq_float (a : F32) : cvtzu64 a = (Float32.ofBits a.bits).toUInt64 :=
  UInt64.toBitVec_inj.1 <| Core.ofBits32_toUInt64 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a.toBits

theorem uint64_toFloat32 (n : UInt64) : F32.mk n.toFloat32.toBits = ofUInt64 n :=
  F32.ext (Core.ofUInt64_toFloat32 (aarch64Policy_coreCompatible _).flushOutput n)

/-- The model's `toInt64` is `cvtzs64` (the signed conversions of `Float32` itself are in
`AArch64Float.LeanFloatSInt`). -/
theorem model_toInt64 (a : Float32) : a.toModel.toInt64 = cvtzs64 ⟨a.toBits⟩ :=
  Int64.toBitVec_inj.1 <| Core.model32_toInt64 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a

theorem cvtzs64_eq_model (a : F32) : cvtzs64 a = (Float32.ofBits a.bits).toModel.toInt64 :=
  Int64.toBitVec_inj.1 <| Core.modelOfBits32_toInt64 (aarch64Policy_coreCompatible _).flushInput (aarch64Policy_saturatingInt _) a.toBits

theorem model_ofInt64 (n : Int64) : F32.mk (Float32.Model.ofInt64 n).toBits = ofInt64 n :=
  F32.ext (Core.model32_ofInt64 (aarch64Policy_coreCompatible _).flushOutput n)

end F32

end AArch64Float
