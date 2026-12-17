/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Consumer.Basic

open IEEEFloat

@[expose] public section

/-!
# `float → int` through `double`

A code generator may convert a `float` to an integer by widening first:

```
        cvtss2sd  xmm0, xmm0
        cvttsd2si eax, xmm0       ; or rax for int64
```

instead of `cvttss2si eax, xmm0`.  Widening is exact (`convert_finite`) and keeps the sign,
so the truncation, its range check and its exactness are unchanged:

* **results**: always equal to `cvttss2si` (`f32ToI32ViaF64_fst`, `f32ToI64ViaF64_fst`),
  for every input including NaNs (both give the integer indefinite value) and infinities;
* **flags**: equal except for **one difference**, the *denormal-operand* flag.  `cvtss2sd`
  raises DE for a subnormal input; `cvttss2si` never raises DE.  So the sequence's flags are
  the direct flags with `denormal := x.isSubnormal` added (`f32ToI32ViaF64_eq`).  A signalling
  NaN is *not* a difference: `cvtss2sd` raises invalid for it, and `cvttsd2si` of the
  resulting quiet NaN raises invalid as well, exactly as `cvttss2si` of the signalling NaN.

**Contract for consumers: result-only equality.**  The sequence may replace `cvttss2si` where
only the integer result is observed (`f32ToI32ViaF64_result_only`,
`f32ToI64ViaF64_result_only`), or where the flags are observed but the input is known not to
be subnormal (`f32ToI32ViaF64_snd_of_not_subnormal`).  It is **not** flag-equivalent when
MXCSR is observable: for every subnormal input it adds DE (`f32ToI32ViaF64_flags_ne`,
`f32ToI64ViaF64_flags_ne`); use `cvttss2si` directly where flag preservation is required.
DE is not a C exception, so the C-level conversion `(int)f` is unaffected.
-/

namespace X86Float

open RatPow Grid

namespace Consumer

/-- `cvtss2sd` then `cvttsd2si r32`. -/
def f32ToI32ViaF64 (x : F32) : Int32 × Flags :=
  let r1 := F32.toF64With x       -- cvtss2sd xmm0, xmm0
  let r2 := F64.cvtt32With r1.1   -- cvttsd2si eax, xmm0
  (r2.1, r1.2 ||| r2.2)

/-- `cvtss2sd` then `cvttsd2si r64`. -/
def f32ToI64ViaF64 (x : F32) : Int64 × Flags :=
  let r1 := F32.toF64With x       -- cvtss2sd xmm0, xmm0
  let r2 := F64.cvtt64With r1.1   -- cvttsd2si rax, xmm0
  (r2.1, r1.2 ||| r2.2)

variable {f g : Format}

/-- Truncation only sees the sign and the rational value. -/
theorem truncate_congr {v : Value f} {w : Value g} (hs : v.sign = w.sign) (hr : v.rat = w.rat) :
    Spec.truncate f v = Spec.truncate g w := by
  unfold Spec.truncate; rw [hs, hr]

/-- **Truncating after an exact widening** is truncating directly, at every width. -/
theorem cvtt_convert (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    (rm : RoundingMode) (w : Nat) (x : Bits f) :
    Spec.toInt x86Policy g .towardZero true w (Spec.convert x86Policy rm f g x).1 = Spec.toInt x86Policy f .towardZero true w x := by
  rcases Bits.trichotomy x with ⟨hn, -, -⟩ | ⟨-, hi, -⟩ | ⟨-, -, hfin⟩
  · rw [SSE.convert_nan _ _ _ hn,
      SSE.cvtt_of_toInt?_none w (SSE.toInt?_of_isNaN _ _ (NaN.convert_isNaN f g hg x)),
      SSE.cvtt_of_toInt?_none w (SSE.toInt?_of_isNaN _ _ hn)]
  · rw [SSE.convert_table]
    simp only [Bits.isNaN_eq_false_of_isInf hi, hi, Bool.false_eq_true, ↓reduceIte]
    rw [SSE.cvtt_of_toInt?_none w (SSE.toInt?_of_isInf _ _ (Spec.inf_isInf _)),
      SSE.cvtt_of_toInt?_none w (SSE.toInt?_of_isInf _ _ hi)]
  · have hT := SSE.toInt?_convert hf hg hp he rm (x := x)
    obtain ⟨v, h1, h2, -, -, h5⟩ := X86Float.convert_finite hf hg hp he rm x hfin
    rw [h1] at hT ⊢
    have hrat : (decode (encode v)).rat = (decode x).rat := by
      rw [decode_encode h2]; unfold Value.rat; rw [h5]
    simp only [SSE.toInt_eq_toInt?]
    rw [hT, hrat]

/-- The flags of the widening: invalid for a signalling NaN, denormal for a subnormal, nothing
else. -/
theorem convert_flags_or_cvtt (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    (rm : RoundingMode) (w : Nat) (x : Bits f) :
    ((Spec.convert x86Policy rm f g x).2 ||| (Spec.toInt x86Policy f .towardZero true w x).2) =
      ((Spec.toInt x86Policy f .towardZero true w x).2 ||| { denormal := x.isSubnormal }) := by
  rcases Bits.trichotomy x with ⟨hn, -, -⟩ | ⟨-, hi, -⟩ | ⟨-, -, hfin⟩
  · rw [SSE.convert_nan _ _ _ hn, (NaN.convert_isQNaN f g hg x).2.2,
      SSE.cvtt_of_toInt?_none w (SSE.toInt?_of_isNaN _ _ hn)]
    have : x.isSubnormal = false := by
      unfold Bits.isSubnormal; unfold Bits.isNaN at hn
      cases h : decode x <;> simp_all [Value.isNaN, Value.isSubnormal, Value.cls]
      split <;> simp
    rw [this]
    apply Flags.ext' <;> simp
  · rw [SSE.convert_table]
    simp only [Bits.isNaN_eq_false_of_isInf hi, hi, Bool.false_eq_true, ↓reduceIte]
    have : x.isSubnormal = false := by
      unfold Bits.isSubnormal; unfold Bits.isInf at hi
      cases h : decode x <;> simp_all [Value.isInf, Value.isSubnormal, Value.cls]
    rw [this, Flags.empty_or, Flags.denormal_false, Flags.or_empty]
  · obtain ⟨v, h1, -⟩ := X86Float.convert_finite hf hg hp he rm x hfin
    rw [h1]
    exact Flags.or_comm _ _

/-- The sequence, generically: truncating after a widening is truncating directly, with the
denormal flag of the input added. -/
theorem cvtt_via (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    (rm : RoundingMode) (w : Nat) (x : Bits f) :
    ((Spec.toInt x86Policy g .towardZero true w (Spec.convert x86Policy rm f g x).1).1,
      (Spec.convert x86Policy rm f g x).2 ||| (Spec.toInt x86Policy g .towardZero true w (Spec.convert x86Policy rm f g x).1).2) =
    ((Spec.toInt x86Policy f .towardZero true w x).1, (Spec.toInt x86Policy f .towardZero true w x).2 ||| { denormal := x.isSubnormal }) := by
  rw [cvtt_convert hf hg hp he, convert_flags_or_cvtt hf hg hp he]

/-- **`float → int32` via `double`**: the sequence is `cvttss2si r32` with the denormal flag
of the input added. -/
theorem f32ToI32ViaF64_eq (x : F32) :
    f32ToI32ViaF64 x =
      ((F32.cvtt32With x).1, (F32.cvtt32With x).2 ||| { denormal := x.isSubnormal }) :=
  congrArg (fun p => (Int32.ofBitVec p.1, p.2))
    (cvtt_via (f := Format.binary32) (g := Format.binary64) Format.binary32_wf Format.binary64_wf
      (by decide) (by decide) .nearestEven 32 x.toBits)

/-- **`float → int64` via `double`**: the sequence is `cvttss2si r64` with the denormal flag
of the input added. -/
theorem f32ToI64ViaF64_eq (x : F32) :
    f32ToI64ViaF64 x =
      ((F32.cvtt64With x).1, (F32.cvtt64With x).2 ||| { denormal := x.isSubnormal }) :=
  congrArg (fun p => (Int64.ofBitVec p.1, p.2))
    (cvtt_via (f := Format.binary32) (g := Format.binary64) Format.binary32_wf Format.binary64_wf
      (by decide) (by decide) .nearestEven 64 x.toBits)

theorem f32ToI32ViaF64_fst (x : F32) : (f32ToI32ViaF64 x).1 = F32.cvtt32 x := by
  rw [f32ToI32ViaF64_eq]; rfl

theorem f32ToI64ViaF64_fst (x : F32) : (f32ToI64ViaF64 x).1 = F32.cvtt64 x := by
  rw [f32ToI64ViaF64_eq]; rfl

/-- The flags agree exactly when the input is not subnormal. -/
theorem f32ToI32ViaF64_snd_of_not_subnormal {x : F32} (h : x.isSubnormal = false) :
    (f32ToI32ViaF64 x).2 = (F32.cvtt32With x).2 := by
  rw [f32ToI32ViaF64_eq, h, Flags.denormal_false, Flags.or_empty]

theorem f32ToI64ViaF64_snd_of_not_subnormal {x : F32} (h : x.isSubnormal = false) :
    (f32ToI64ViaF64 x).2 = (F32.cvtt64With x).2 := by
  rw [f32ToI64ViaF64_eq, h, Flags.denormal_false, Flags.or_empty]

/-- **Result-only equality**: the integer the sequence produces is that of `cvttss2si`, for
every input.  The flags are not equal in general (`f32ToI32ViaF64_flags_ne`). -/
theorem f32ToI32ViaF64_result_only (x : F32) : (f32ToI32ViaF64 x).1 = F32.cvtt32 x :=
  f32ToI32ViaF64_fst x

/-- **Result-only equality** for the 64-bit destination. -/
theorem f32ToI64ViaF64_result_only (x : F32) : (f32ToI64ViaF64 x).1 = F32.cvtt64 x :=
  f32ToI64ViaF64_fst x

theorem cvtt_denormal_false {f : Format} (w : Nat) (x : Bits f) :
    (Spec.toInt x86Policy f .towardZero true w x).2.denormal = false := by
  simp only [SSE.toInt_eq_toInt?]; split <;> rfl

/-- The flags differ for every subnormal input: the sequence raises DE, `cvttss2si` never does. -/
theorem f32ToI32ViaF64_flags_ne {x : F32} (h : x.isSubnormal = true) :
    (f32ToI32ViaF64 x).2 ≠ (F32.cvtt32With x).2 := by
  rw [f32ToI32ViaF64_eq, h]
  intro he
  have := congrArg Flags.denormal he
  have h2 := cvtt_denormal_false (f := F32.fmt) 32 x.toBits
  simp only [F32.cvtt32With] at this
  change ((Spec.toInt x86Policy F32.fmt .towardZero true 32 x.toBits).2.denormal || true) = _ at this
  rw [h2] at this; simp at this

/-- The flags differ for every subnormal input (64-bit destination). -/
theorem f32ToI64ViaF64_flags_ne {x : F32} (h : x.isSubnormal = true) :
    (f32ToI64ViaF64 x).2 ≠ (F32.cvtt64With x).2 := by
  rw [f32ToI64ViaF64_eq, h]
  intro he
  have := congrArg Flags.denormal he
  have h2 := cvtt_denormal_false (f := F32.fmt) 64 x.toBits
  simp only [F32.cvtt64With] at this
  change ((Spec.toInt x86Policy F32.fmt .towardZero true 64 x.toBits).2.denormal || true) = _ at this
  rw [h2] at this; simp at this

/-- The difference is real: the smallest positive subnormal `float` converts to `0` either
way, but only the sequence raises DE. -/
theorem f32ToI32ViaF64_denormal_example :
    f32ToI32ViaF64 (.ofBits 0x00000001#32) = (0, { denormal := true, precision := true }) ∧
      F32.cvtt32With (.ofBits 0x00000001#32) = (0, { precision := true }) := by
  constructor <;> decide +kernel

end Consumer

end X86Float
