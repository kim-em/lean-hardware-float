/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float.Consumer.Basic

/-!
# `fmin` and `fmax`

Raw `minsd`/`maxsd` return the second operand whenever either operand is a NaN or both are
zeros, so they do not implement C `fmin`/`fmax`.  The C view (`X86Float.C.fmin`) fixes this
library's policy: a single NaN argument loses; two NaNs give the first argument quieted; for
two zeros `fmin` ORs and `fmax` ANDs the sign bits; otherwise the numerically smaller (larger)
argument.  This branch-free SSE2 sequence implements that policy exactly (`a` in `xmm0`,
`b` in `xmm1`, result in `xmm0`; for `float` use the `ss`/`ps` forms and `QNAN = 0x00400000`):

```
        movapd     xmm2, xmm0
        cmpunordsd xmm2, xmm2          ; ma = isnan(a) ? ~0 : 0
        movapd     xmm3, xmm1
        cmpunordsd xmm3, xmm3          ; mb = isnan(b) ? ~0 : 0
        movapd     xmm4, xmm2
        andpd      xmm4, [QNAN]        ; QNAN = 0x0008000000000000, the quiet bit
        orpd       xmm0, xmm4          ; a' = a | (ma & QNAN): a quieted if it is a NaN
        movapd     xmm4, xmm3
        andpd      xmm4, xmm0          ; mb & a'
        andnpd     xmm3, xmm1          ; ~mb & b
        orpd       xmm3, xmm4          ; x = mb ? a' : b
        movapd     xmm4, xmm2
        andpd      xmm4, xmm3          ; ma & x
        andnpd     xmm2, xmm0          ; ~ma & a'
        orpd       xmm2, xmm4          ; y = ma ? x : a'
        movapd     xmm0, xmm2
        minsd      xmm0, xmm3          ; minsd(y, x) = y < x ? y : x
        minsd      xmm3, xmm2          ; minsd(x, y) = x < y ? x : y
        orpd       xmm0, xmm3          ; fmin = minsd(y, x) | minsd(x, y)
```

(`fmax`: `maxsd` in place of `minsd`, and the last instruction `andpd`.)

Why it works: after the two selects, `x` and `y` are the arguments with a NaN replaced by
the other argument (`b`'s NaN by `a'`, then `a`'s NaN by `x`), so either both are the same
value (one or two NaN arguments; with two, both are `a` quieted) or they are `b` and `a`.
For equal operands `minsd` returns that operand, so the OR is the operand itself; for two
non-NaN arguments the two `minsd`s return the smaller one twice, or, for two zeros (and only
then, since equal nonzero values have equal bits), `b` and `a`, whose OR is `−0` if either is.

**What is proved** (`fminF64_eq`, `fmaxF64_eq`, `fminF32_eq`, `fmaxF32_eq`): the result bits
equal `C.Double.fmin`/`C.Double.fmax`/`C.Single.fmin`/`C.Single.fmax` exactly, for every pair
of bit patterns, NaN payloads and signalling NaNs included.  Flags are not modelled (the C
view does not specify flags for `fmin`/`fmax`); in hardware, `cmpunordsd` raises invalid for a
signalling NaN and `minsd`/`maxsd` raise invalid for any NaN operand.
-/

namespace X86Float

open RatPow Grid

namespace Consumer

variable {f : Format}

/-! ## The sequences, generically -/

/-- The mask `cmpunord a b` produces. -/
def unordMask (f : Format) (a b : Bits f) : Bits f :=
  if Spec.cmp f a b == .unordered then BitVec.allOnes f.width else 0

/-- `(m & u) | (~m & v)`: the select of `u` and `v` by the mask `m` (`andpd`, `andnpd`, `orpd`). -/
def maskSelect (m u v : Bits f) : Bits f := (~~~m &&& v) ||| (m &&& u)

/-- The NaN-replaced operands `(y, x)` of the sequence. -/
def minmaxOperands (f : Format) (a b : Bits f) : Bits f × Bits f :=
  let ma := unordMask f a a
  let mb := unordMask f b b
  let a' := a ||| (ma &&& Bits.quietMask f)
  let x := maskSelect mb a' b
  let y := maskSelect ma x a'
  (y, x)

/-- The `fmin` sequence, generically. -/
def fminSeq (f : Format) (a b : Bits f) : Bits f :=
  let (y, x) := minmaxOperands f a b
  (Spec.min f y x).1 ||| (Spec.min f x y).1

/-- The `fmax` sequence, generically. -/
def fmaxSeq (f : Format) (a b : Bits f) : Bits f :=
  let (y, x) := minmaxOperands f a b
  (Spec.max f y x).1 &&& (Spec.max f x y).1

/-! ## The sequences, instruction by instruction -/

/-- The quiet bit of a `double`. -/
def qnanBit64 : BitVec 64 := 0x0008000000000000#64
/-- The quiet bit of a `float`. -/
def qnanBit32 : BitVec 32 := 0x00400000#32

/-- `fmin` for `double` (see the module doc). -/
def fminF64 (a b : BitVec 64) : BitVec 64 :=
  let ma := cmpunordsd a a
  let mb := cmpunordsd b b
  let a' := orpd a (andpd ma qnanBit64)
  let x := orpd (andnpd mb b) (andpd mb a')
  let y := orpd (andnpd ma a') (andpd ma x)
  orpd (F64.min y x) (F64.min x y)

/-- `fmax` for `double`. -/
def fmaxF64 (a b : BitVec 64) : BitVec 64 :=
  let ma := cmpunordsd a a
  let mb := cmpunordsd b b
  let a' := orpd a (andpd ma qnanBit64)
  let x := orpd (andnpd mb b) (andpd mb a')
  let y := orpd (andnpd ma a') (andpd ma x)
  andpd (F64.max y x) (F64.max x y)

/-- `fmin` for `float`. -/
def fminF32 (a b : BitVec 32) : BitVec 32 :=
  let ma := cmpunordss a a
  let mb := cmpunordss b b
  let a' := orps a (andps ma qnanBit32)
  let x := orps (andnps mb b) (andps mb a')
  let y := orps (andnps ma a') (andps ma x)
  orps (F32.min y x) (F32.min x y)

/-- `fmax` for `float`. -/
def fmaxF32 (a b : BitVec 32) : BitVec 32 :=
  let ma := cmpunordss a a
  let mb := cmpunordss b b
  let a' := orps a (andps ma qnanBit32)
  let x := orps (andnps mb b) (andps mb a')
  let y := orps (andnps ma a') (andps ma x)
  andps (F32.max y x) (F32.max x y)

/-! ## Lemmas -/

theorem unordMask_self (a : Bits f) :
    unordMask f a a = if a.isNaN then BitVec.allOnes f.width else 0 := by
  unfold unordMask
  cases h : a.isNaN
  · have : Spec.cmp f a a ≠ .unordered := by
      rw [ne_eq, Spec.cmp_unordered_iff]; simp [h]
    simp [this]
  · have : Spec.cmp f a a = .unordered := (Spec.cmp_unordered_iff a a).mpr (.inl h)
    simp [this]

theorem maskSelect_ones (u v : Bits f) : maskSelect (BitVec.allOnes f.width) u v = u := by
  simp [maskSelect]

theorem maskSelect_zero (u v : Bits f) : maskSelect (0#f.width) u v = v := by
  simp [maskSelect]

theorem min_self (a : Bits f) : (Spec.min f a a).1 = a := by
  unfold Spec.min; split <;> rfl

theorem max_self (a : Bits f) : (Spec.max f a a).1 = a := by
  unfold Spec.max; split <;> rfl

/-- Numerically equal values that are not both zeros have equal bits. -/
theorem eq_of_cmp_eq {a b : Bits f} (hf : f.WF) (h : Spec.cmp f a b = .eq)
    (hz : ¬ (a.isZero = true ∧ b.isZero = true)) : a = b := by
  obtain ⟨-, -, h⟩ := (Spec.cmp_eq_iff a b).mp h
  rcases h with ⟨s, h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact decode_injective (by rw [h1, h2])
  · by_cases h0 : (decode a).rat = 0
    · exact absurd ⟨Spec.isZero_of_rat_eq_zero h1 h0, Spec.isZero_of_rat_eq_zero h2 (h3 ▸ h0)⟩ hz
    · have h0' : (decode b).rat ≠ 0 := h3 ▸ h0
      apply decode_injective
      have ra : (decode a).toRat? = some (decode a).rat := by
        unfold Bits.isFinite at h1
        cases hd : decode a <;> simp_all [Value.isFinite, Value.rat, Value.toRat?]
      have rb : (decode b).toRat? = some (decode a).rat := by
        rw [h3]
        unfold Bits.isFinite at h2
        cases hd : decode b <;> simp_all [Value.isFinite, Value.rat, Value.toRat?]
      refine Value.eq_of_toRat?_eq hf (decode_valid a) (decode_valid b) ra rb ?_
      rw [Ref.decode_sign, Ref.decode_sign, ← Spec.decide_rat_neg h1 h0, ← Spec.decide_rat_neg h2 h0', h3]

/-- The operands after the NaN replacement, by case. -/
theorem minmaxOperands_cases (a b : Bits f) :
    minmaxOperands f a b =
      if a.isNaN && b.isNaN then (Bits.quiet a, Bits.quiet a)
      else if a.isNaN then (b, b)
      else if b.isNaN then (a, a)
      else (a, b) := by
  unfold minmaxOperands
  simp only [unordMask_self]
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp [maskSelect_ones, maskSelect_zero, Bits.quiet]

/-- **The `fmin` sequence implements `C.fmin`**, on every pair of bit patterns. -/
theorem fminSeq_eq (hf : f.WF) (a b : Bits f) : fminSeq f a b = C.fmin a b := by
  unfold fminSeq C.fmin
  rw [minmaxOperands_cases]
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp only [Bool.and_self, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, min_self, BitVec.or_self]
  -- two non-NaN operands
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rw [ite_eq_left_of_eq_true _ _ (by simp [hz.1, hz.2])]
    have hc : Spec.cmp f a b = .eq := by
      rw [Spec.cmp_eq_iff]
      refine ⟨ha, hb, .inr ⟨Bits.isFinite_of_isZero hz.1, Bits.isFinite_of_isZero hz.2, ?_⟩⟩
      rw [Spec.rat_eq_zero_of_isZero hz.1, Spec.rat_eq_zero_of_isZero hz.2]
    have hc' : Spec.cmp f b a = .eq := (Spec.cmp_eq_comm a b).mp hc
    rw [Spec.min_fst, Spec.min_fst, hc, hc']
    simp only [reduceCtorEq, ↓reduceIte]
    exact BitVec.or_comm b a
  · rw [ite_eq_right_of_eq_false _ _ (by simpa using hz)]
    rw [Spec.min_fst, Spec.min_fst, Spec.cmp_swap a b]
    rcases Spec.cmp_cases a b with h | h | h | h <;> rw [h] <;> simp only [Spec.Cmp.swap,
      reduceCtorEq, ↓reduceIte, beq_self_eq_true, BitVec.or_self]
    all_goals first
      | rfl
      | (rw [eq_of_cmp_eq hf h hz]; simp)
      | exact absurd ((Spec.cmp_unordered_iff a b).mp h) (by simp [ha, hb])

/-- **The `fmax` sequence implements `C.fmax`**, on every pair of bit patterns. -/
theorem fmaxSeq_eq (hf : f.WF) (a b : Bits f) : fmaxSeq f a b = C.fmax a b := by
  unfold fmaxSeq C.fmax
  rw [minmaxOperands_cases]
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp only [Bool.and_self, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, max_self, BitVec.and_self]
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rw [ite_eq_left_of_eq_true _ _ (by simp [hz.1, hz.2])]
    have hc : Spec.cmp f a b = .eq := by
      rw [Spec.cmp_eq_iff]
      refine ⟨ha, hb, .inr ⟨Bits.isFinite_of_isZero hz.1, Bits.isFinite_of_isZero hz.2, ?_⟩⟩
      rw [Spec.rat_eq_zero_of_isZero hz.1, Spec.rat_eq_zero_of_isZero hz.2]
    have hc' : Spec.cmp f b a = .eq := (Spec.cmp_eq_comm a b).mp hc
    rw [Spec.max_fst, Spec.max_fst, hc, hc']
    simp only [reduceCtorEq, ↓reduceIte]
    exact BitVec.and_comm b a
  · rw [ite_eq_right_of_eq_false _ _ (by simpa using hz)]
    rw [Spec.max_fst, Spec.max_fst, Spec.cmp_swap a b]
    rcases Spec.cmp_cases a b with h | h | h | h <;> rw [h] <;> simp only [Spec.Cmp.swap,
      reduceCtorEq, ↓reduceIte, beq_self_eq_true, BitVec.and_self]
    all_goals first
      | rfl
      | (rw [eq_of_cmp_eq hf h hz]; simp)
      | exact absurd ((Spec.cmp_unordered_iff a b).mp h) (by simp [ha, hb])

/-! ## The instruction-level sequences -/

theorem qnanBit64_eq : qnanBit64 = Bits.quietMask Format.binary64 :=
  (by decide : qnanBit64 = (show BitVec 64 from Bits.quietMask Format.binary64))
theorem qnanBit32_eq : qnanBit32 = Bits.quietMask Format.binary32 :=
  (by decide : qnanBit32 = (show BitVec 32 from Bits.quietMask Format.binary32))

theorem fminF64_eq_seq (a b : BitVec 64) : fminF64 a b = fminSeq Format.binary64 a b := by
  unfold fminF64; rw [qnanBit64_eq]; rfl
theorem fmaxF64_eq_seq (a b : BitVec 64) : fmaxF64 a b = fmaxSeq Format.binary64 a b := by
  unfold fmaxF64; rw [qnanBit64_eq]; rfl
theorem fminF32_eq_seq (a b : BitVec 32) : fminF32 a b = fminSeq Format.binary32 a b := by
  unfold fminF32; rw [qnanBit32_eq]; rfl
theorem fmaxF32_eq_seq (a b : BitVec 32) : fmaxF32 a b = fmaxSeq Format.binary32 a b := by
  unfold fmaxF32; rw [qnanBit32_eq]; rfl

/-- The `double` `fmin` sequence equals `C.Double.fmin` on every pair of bit patterns. -/
theorem fminF64_eq (a b : BitVec 64) : fminF64 a b = C.Double.fmin a b := by
  exact (fminF64_eq_seq a b).trans (fminSeq_eq Format.binary64_wf a b)
/-- The `double` `fmax` sequence equals `C.Double.fmax`. -/
theorem fmaxF64_eq (a b : BitVec 64) : fmaxF64 a b = C.Double.fmax a b := by
  exact (fmaxF64_eq_seq a b).trans (fmaxSeq_eq Format.binary64_wf a b)
/-- The `float` `fmin` sequence equals `C.Single.fmin`. -/
theorem fminF32_eq (a b : BitVec 32) : fminF32 a b = C.Single.fmin a b := by
  exact (fminF32_eq_seq a b).trans (fminSeq_eq Format.binary32_wf a b)
/-- The `float` `fmax` sequence equals `C.Single.fmax`. -/
theorem fmaxF32_eq (a b : BitVec 32) : fmaxF32 a b = C.Single.fmax a b := by
  exact (fmaxF32_eq_seq a b).trans (fmaxSeq_eq Format.binary32_wf a b)

end Consumer

end X86Float
