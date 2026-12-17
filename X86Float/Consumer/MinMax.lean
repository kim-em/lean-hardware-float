/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Consumer.Basic

open IEEEFloat

@[expose] public section

/-!
# `fmin` and `fmax`

Raw `minsd`/`maxsd` return the second operand whenever either operand is a NaN or both are
zeros, so they do not implement C `fmin`/`fmax`.  The C view (`IEEEFloat.C.fmin`) fixes this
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
        orpd       xmm4, xmm3          ; m = ma | mb: some argument is a NaN
        andpd      xmm2, [QNAN]        ; QNAN = 0x0008000000000000, the quiet bit
        orpd       xmm2, xmm0          ; a' = a | (ma & QNAN): a quieted if it is a NaN
        andpd      xmm2, xmm3          ; mb & a'
        andnpd     xmm3, xmm1          ; ~mb & b
        orpd       xmm3, xmm2          ; x = mb ? a' : b, the result if m
        movapd     xmm5, xmm4
        andnpd     xmm5, xmm0          ; a0 = ~m & a (+0 if m)
        movapd     xmm6, xmm4
        andnpd     xmm6, xmm1          ; b0 = ~m & b (+0 if m)
        movapd     xmm7, xmm5
        minsd      xmm7, xmm6          ; minsd(a0, b0)
        minsd      xmm6, xmm5          ; minsd(b0, a0)
        orpd       xmm7, xmm6          ; r = minsd(a0, b0) | minsd(b0, a0)
        andpd      xmm3, xmm4          ; m & x
        andnpd     xmm4, xmm7          ; ~m & r
        orpd       xmm4, xmm3          ; fmin = m ? x : r
        movapd     xmm0, xmm4
```

(`fmax`: `maxsd` in place of `minsd`, and `andpd` in place of the `orpd` that forms `r`.)

Why it works: if some argument is a NaN, the result is `x`, which is `b` when only `a` is a
NaN and `a'` otherwise (`a` itself when only `b` is a NaN, `a` quieted when both are).  If
neither is, the result is `r` with `a0 = a`, `b0 = b`: the two `minsd`s return the smaller
argument twice, or, for two zeros (and only then, since equal nonzero values have equal
bits), `b` and `a`, whose OR is `−0` if either is.

**No NaN reaches `minsd`/`maxsd`.**  They raise invalid for *any* NaN operand, quiet or
signalling, which C does not allow for `fmin(qNaN, qNaN)`.  So when some argument is a NaN
both of their operands are replaced by `+0` (`a0`, `b0`), and the result is selected from
`x` instead.  `cmpunordsd` is a quiet predicate: it raises invalid only for a signalling NaN.

**What is proved.**
* Results (`fminF64_eq`, `fmaxF64_eq`, `fminF32_eq`, `fmaxF32_eq`): the result bits equal
  `C.Double.fmin`/`C.Double.fmax`/`C.Single.fmin`/`C.Single.fmax` exactly, for every pair of
  bit patterns, NaN payloads and signalling NaNs included.
* Flags (`fminSeqFlags_eq`, `fmaxSeqFlags_eq`): the union of the flags of the four flag-raising
  instructions (two `cmpunord`, two `min`/`max`) is exactly
  `{ invalid := isSNaN a || isSNaN b, denormal := isSubnormal a || isSubnormal b }`, in every
  rounding mode (none of them rounds).  In particular (`fminSeq_annexF`, `fmaxSeq_annexF`) the
  flags meet the C contract `C.MinMaxFlagsOK`: invalid only for a signalling NaN argument, and
  none of divide-by-zero, overflow, underflow, inexact.  The x86 denormal-operand flag (DE) is
  not a C exception (`FE_ALL_EXCEPT` does not include it) and is outside the contract.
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

/-- The intermediate values of the sequence: the NaN mask `m`, the NaN result `x`, and the
operands `(a0, b0)` of `minsd`/`maxsd` (both `+0` when some argument is a NaN). -/
structure MinMaxParts (f : Format) where
  m : Bits f
  x : Bits f
  a0 : Bits f
  b0 : Bits f

/-- The masks and operands of the sequence. -/
def minmaxParts (f : Format) (a b : Bits f) : MinMaxParts f :=
  let ma := unordMask f a a
  let mb := unordMask f b b
  let m := ma ||| mb
  let a' := (ma &&& Bits.quietMask f) ||| a
  let x := (~~~mb &&& b) ||| (a' &&& mb)
  { m, x, a0 := ~~~m &&& a, b0 := ~~~m &&& b }

/-- The `fmin` sequence, generically. -/
def fminSeq (f : Format) (a b : Bits f) : Bits f :=
  let p := minmaxParts f a b
  (~~~p.m &&& ((SSE.min f p.a0 p.b0).1 ||| (SSE.min f p.b0 p.a0).1)) ||| (p.x &&& p.m)

/-- The `fmax` sequence, generically. -/
def fmaxSeq (f : Format) (a b : Bits f) : Bits f :=
  let p := minmaxParts f a b
  (~~~p.m &&& ((SSE.max f p.a0 p.b0).1 &&& (SSE.max f p.b0 p.a0).1)) ||| (p.x &&& p.m)

/-- The flags the `fmin` sequence raises: the union of those of its two `cmpunord`s and two
`min`s (the logical operations raise none). -/
def fminSeqFlags (f : Format) (a b : Bits f) : Flags :=
  let p := minmaxParts f a b
  (Spec.unordered x86Policy f a a).2 ||| (Spec.unordered x86Policy f b b).2 |||
    (SSE.min f p.a0 p.b0).2 ||| (SSE.min f p.b0 p.a0).2

/-- The flags the `fmax` sequence raises. -/
def fmaxSeqFlags (f : Format) (a b : Bits f) : Flags :=
  let p := minmaxParts f a b
  (Spec.unordered x86Policy f a a).2 ||| (Spec.unordered x86Policy f b b).2 |||
    (SSE.max f p.a0 p.b0).2 ||| (SSE.max f p.b0 p.a0).2

/-! ## The sequences, instruction by instruction -/

/-- The quiet bit of a `double`. -/
def qnanBit64 : UInt64 := 0x0008000000000000
/-- The quiet bit of a `float`. -/
def qnanBit32 : UInt32 := 0x00400000

/-- `fmin` for `double` (see the module doc). -/
def fminF64 (a b : F64) : F64 :=
  let a := a.bits
  let b := b.bits
  let ma := cmpunordsd a a
  let mb := cmpunordsd b b
  let m := orpd ma mb
  let a' := orpd (andpd ma qnanBit64) a
  let x := orpd (andnpd mb b) (andpd a' mb)
  let a0 := andnpd m a
  let b0 := andnpd m b
  let r := orpd (F64.min ⟨a0⟩ ⟨b0⟩).bits (F64.min ⟨b0⟩ ⟨a0⟩).bits
  ⟨orpd (andnpd m r) (andpd x m)⟩

/-- `fmax` for `double`. -/
def fmaxF64 (a b : F64) : F64 :=
  let a := a.bits
  let b := b.bits
  let ma := cmpunordsd a a
  let mb := cmpunordsd b b
  let m := orpd ma mb
  let a' := orpd (andpd ma qnanBit64) a
  let x := orpd (andnpd mb b) (andpd a' mb)
  let a0 := andnpd m a
  let b0 := andnpd m b
  let r := andpd (F64.max ⟨a0⟩ ⟨b0⟩).bits (F64.max ⟨b0⟩ ⟨a0⟩).bits
  ⟨orpd (andnpd m r) (andpd x m)⟩

/-- `fmin` for `float`. -/
def fminF32 (a b : F32) : F32 :=
  let a := a.bits
  let b := b.bits
  let ma := cmpunordss a a
  let mb := cmpunordss b b
  let m := orps ma mb
  let a' := orps (andps ma qnanBit32) a
  let x := orps (andnps mb b) (andps a' mb)
  let a0 := andnps m a
  let b0 := andnps m b
  let r := orps (F32.min ⟨a0⟩ ⟨b0⟩).bits (F32.min ⟨b0⟩ ⟨a0⟩).bits
  ⟨orps (andnps m r) (andps x m)⟩

/-- `fmax` for `float`. -/
def fmaxF32 (a b : F32) : F32 :=
  let a := a.bits
  let b := b.bits
  let ma := cmpunordss a a
  let mb := cmpunordss b b
  let m := orps ma mb
  let a' := orps (andps ma qnanBit32) a
  let x := orps (andnps mb b) (andps a' mb)
  let a0 := andnps m a
  let b0 := andnps m b
  let r := andps (F32.max ⟨a0⟩ ⟨b0⟩).bits (F32.max ⟨b0⟩ ⟨a0⟩).bits
  ⟨orps (andnps m r) (andps x m)⟩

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

theorem min_self (a : Bits f) : (SSE.min f a a).1 = a := by
  unfold SSE.min; split <;> rfl

theorem max_self (a : Bits f) : (SSE.max f a a).1 = a := by
  unfold SSE.max; split <;> rfl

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
      rw [Ref.decode_sign, Ref.decode_sign, ← SSE.decide_rat_neg h1 h0, ← SSE.decide_rat_neg h2 h0', h3]

/-- The all-zero encoding is `+0` (in a well-formed format). -/
theorem decode_zeroBits (hf : f.WF) : decode (0#f.width) = .finite false 0 0 := by
  have hb : Bits.bexp (f := f) 0#f.width = 0 := by simp [Bits.bexp]
  have hm : f.maxBExp ≠ 0 := by
    unfold Format.maxBExp
    have : 2 ^ 2 ≤ 2 ^ f.e := Nat.pow_le_pow_right (n := 2) (by lia) hf.1
    lia
  simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  simp [hb, Ne.symm hm, Bits.sign, Bits.frac]

theorem zeroBits_isNaN (hf : f.WF) : Bits.isNaN (f := f) 0#f.width = false := by
  simp [Bits.isNaN, decode_zeroBits hf, Value.isNaN]

theorem zeroBits_isSubnormal (hf : f.WF) : Bits.isSubnormal (f := f) 0#f.width = false := by
  simp [Bits.isSubnormal, decode_zeroBits hf, Value.isSubnormal, Value.cls]

theorem isSNaN_of_not_isNaN {a : Bits f} (h : a.isNaN = false) : a.isSNaN = false := by
  unfold Bits.isNaN at h; unfold Bits.isSNaN
  cases hd : decode a <;> simp_all [Value.isNaN, Value.isSNaN, Value.cls] <;> split <;> (try split) <;> simp

theorem isSubnormal_of_isNaN {a : Bits f} (h : a.isNaN = true) : a.isSubnormal = false := by
  unfold Bits.isNaN at h; unfold Bits.isSubnormal
  cases hd : decode a <;> simp_all [Value.isNaN, Value.isSubnormal, Value.cls] <;> split <;> (try split) <;> simp

/-- The parts of the sequence when some argument is a NaN: the mask is all ones, `min`/`max`
see two `+0`s, and the result `x` is `b` if only `a` is a NaN, else `a` quieted if a NaN. -/
theorem minmaxParts_nan (a b : Bits f) (h : (a.isNaN || b.isNaN) = true) :
    minmaxParts f a b =
      { m := BitVec.allOnes f.width,
        x := if a.isNaN && b.isNaN then Bits.quiet a else if a.isNaN then b else a,
        a0 := 0, b0 := 0 } := by
  unfold minmaxParts
  simp only [unordMask_self]
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp_all [Bits.quiet, BitVec.or_comm]

/-- The parts of the sequence when neither argument is a NaN: `min`/`max` see `a` and `b`. -/
theorem minmaxParts_num (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false) :
    minmaxParts f a b = { m := 0, x := b, a0 := a, b0 := b } := by
  unfold minmaxParts
  simp [unordMask_self, ha, hb]

/-- The `fmin` sequence, by case. -/
theorem fminSeq_cases (a b : Bits f) :
    fminSeq f a b =
      if a.isNaN && b.isNaN then Bits.quiet a
      else if a.isNaN then b
      else if b.isNaN then a
      else (SSE.min f a b).1 ||| (SSE.min f b a).1 := by
  unfold fminSeq
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · rw [minmaxParts_num a b ha hb]; simp
  all_goals (rw [minmaxParts_nan a b (by simp [ha, hb])]; simp [ha, hb])

/-- The `fmax` sequence, by case. -/
theorem fmaxSeq_cases (a b : Bits f) :
    fmaxSeq f a b =
      if a.isNaN && b.isNaN then Bits.quiet a
      else if a.isNaN then b
      else if b.isNaN then a
      else (SSE.max f a b).1 &&& (SSE.max f b a).1 := by
  unfold fmaxSeq
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · rw [minmaxParts_num a b ha hb]; simp
  all_goals (rw [minmaxParts_nan a b (by simp [ha, hb])]; simp [ha, hb])

/-- **The `fmin` sequence implements `C.fmin`**, on every pair of bit patterns. -/
theorem fminSeq_eq (hf : f.WF) (a b : Bits f) : fminSeq f a b = C.fmin a b := by
  rw [fminSeq_cases]
  unfold C.fmin
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp only [Bool.and_self, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  -- two non-NaN operands
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rw [ite_eq_left_of_eq_true _ _ (by simp [hz.1, hz.2])]
    have hc : Spec.cmp f a b = .eq := by
      rw [Spec.cmp_eq_iff]
      refine ⟨ha, hb, .inr ⟨Bits.isFinite_of_isZero hz.1, Bits.isFinite_of_isZero hz.2, ?_⟩⟩
      rw [Spec.rat_eq_zero_of_isZero hz.1, Spec.rat_eq_zero_of_isZero hz.2]
    have hc' : Spec.cmp f b a = .eq := (Spec.cmp_eq_comm a b).mp hc
    rw [SSE.min_fst, SSE.min_fst, hc, hc']
    simp only [reduceCtorEq, ↓reduceIte]
    exact BitVec.or_comm b a
  · rw [ite_eq_right_of_eq_false _ _ (by simpa using hz)]
    rw [SSE.min_fst, SSE.min_fst, Spec.cmp_swap a b]
    rcases Spec.cmp_cases a b with h | h | h | h <;> rw [h] <;> simp only [Spec.Cmp.swap,
      reduceCtorEq, ↓reduceIte, beq_self_eq_true, BitVec.or_self]
    all_goals first
      | rfl
      | (rw [eq_of_cmp_eq hf h hz]; simp)
      | exact absurd ((Spec.cmp_unordered_iff a b).mp h) (by simp [ha, hb])

/-- **The `fmax` sequence implements `C.fmax`**, on every pair of bit patterns. -/
theorem fmaxSeq_eq (hf : f.WF) (a b : Bits f) : fmaxSeq f a b = C.fmax a b := by
  rw [fmaxSeq_cases]
  unfold C.fmax
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp only [Bool.and_self, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rw [ite_eq_left_of_eq_true _ _ (by simp [hz.1, hz.2])]
    have hc : Spec.cmp f a b = .eq := by
      rw [Spec.cmp_eq_iff]
      refine ⟨ha, hb, .inr ⟨Bits.isFinite_of_isZero hz.1, Bits.isFinite_of_isZero hz.2, ?_⟩⟩
      rw [Spec.rat_eq_zero_of_isZero hz.1, Spec.rat_eq_zero_of_isZero hz.2]
    have hc' : Spec.cmp f b a = .eq := (Spec.cmp_eq_comm a b).mp hc
    rw [SSE.max_fst, SSE.max_fst, hc, hc']
    simp only [reduceCtorEq, ↓reduceIte]
    exact BitVec.and_comm b a
  · rw [ite_eq_right_of_eq_false _ _ (by simpa using hz)]
    rw [SSE.max_fst, SSE.max_fst, Spec.cmp_swap a b]
    rcases Spec.cmp_cases a b with h | h | h | h <;> rw [h] <;> simp only [Spec.Cmp.swap,
      reduceCtorEq, ↓reduceIte, beq_self_eq_true, BitVec.and_self]
    all_goals first
      | rfl
      | (rw [eq_of_cmp_eq hf h hz]; simp)
      | exact absurd ((Spec.cmp_unordered_iff a b).mp h) (by simp [ha, hb])

/-! ## Flags -/

/-- The flags of the sequences, exactly: invalid iff an argument is a signalling NaN, the
denormal-operand flag iff an argument is subnormal, and nothing else. -/
def minmaxFlags (a b : Bits f) : Flags :=
  { invalid := a.isSNaN || b.isSNaN, denormal := a.isSubnormal || b.isSubnormal }

theorem unordered_self_flags (a : Bits f) :
    (Spec.unordered x86Policy f a a).2 = { invalid := a.isSNaN, denormal := a.isSubnormal } := by
  simp only [SSE.unordered_cmp, SSE.cmpDenormal]
  cases h : a.isNaN
  · simp
  · simp [isSubnormal_of_isNaN h]

theorem flags_or_eq (x y : Flags) : x ||| y = ⟨x.invalid || y.invalid, x.denormal || y.denormal,
    x.divByZero || y.divByZero, x.overflow || y.overflow, x.underflow || y.underflow,
    x.precision || y.precision⟩ := rfl

/-- **The flags of the `fmin` sequence**: invalid exactly for a signalling NaN argument (never
for quiet NaNs: no NaN reaches `minsd`), and the denormal-operand flag for a subnormal one. -/
theorem fminSeqFlags_eq (hf : f.WF) (a b : Bits f) : fminSeqFlags f a b = minmaxFlags a b := by
  unfold fminSeqFlags minmaxFlags
  simp only [unordered_self_flags]
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · rw [minmaxParts_num a b ha hb]
    simp [SSE.min, SSE.cmpDenormal, ha, hb, isSNaN_of_not_isNaN ha, isSNaN_of_not_isNaN hb,
      flags_or_eq, Bool.or_comm]
  all_goals
    rw [minmaxParts_nan a b (by simp [ha, hb])]
    simp [SSE.min, SSE.cmpDenormal, zeroBits_isNaN hf, zeroBits_isSubnormal hf, flags_or_eq]

/-- **The flags of the `fmax` sequence** (as `fminSeqFlags_eq`). -/
theorem fmaxSeqFlags_eq (hf : f.WF) (a b : Bits f) : fmaxSeqFlags f a b = minmaxFlags a b := by
  unfold fmaxSeqFlags minmaxFlags
  simp only [unordered_self_flags]
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · rw [minmaxParts_num a b ha hb]
    simp [SSE.max, SSE.cmpDenormal, ha, hb, isSNaN_of_not_isNaN ha, isSNaN_of_not_isNaN hb,
      flags_or_eq, Bool.or_comm]
  all_goals
    rw [minmaxParts_nan a b (by simp [ha, hb])]
    simp [SSE.max, SSE.cmpDenormal, zeroBits_isNaN hf, zeroBits_isSubnormal hf, flags_or_eq]

theorem minmaxFlags_annexF (a b : Bits f) : C.MinMaxFlagsOK a b (minmaxFlags a b) = true := by
  unfold C.MinMaxFlagsOK minmaxFlags
  cases a.isSNaN <;> cases b.isSNaN <;> rfl

/-- The `fmin` sequence meets the Annex F exception contract of `fmin` (`C.MinMaxFlagsOK`). -/
theorem fminSeq_annexF (hf : f.WF) (a b : Bits f) : C.MinMaxFlagsOK a b (fminSeqFlags f a b) = true := by
  rw [fminSeqFlags_eq hf]; exact minmaxFlags_annexF a b

/-- The `fmax` sequence meets the Annex F exception contract of `fmax`. -/
theorem fmaxSeq_annexF (hf : f.WF) (a b : Bits f) : C.MinMaxFlagsOK a b (fmaxSeqFlags f a b) = true := by
  rw [fmaxSeqFlags_eq hf]; exact minmaxFlags_annexF a b

/-! ## The instruction-level sequences -/

theorem qnanBit64_eq : qnanBit64.toBitVec = Bits.quietMask Format.binary64 :=
  (by decide : qnanBit64.toBitVec = (show BitVec 64 from Bits.quietMask Format.binary64))
theorem qnanBit32_eq : qnanBit32.toBitVec = Bits.quietMask Format.binary32 :=
  (by decide : qnanBit32.toBitVec = (show BitVec 32 from Bits.quietMask Format.binary32))

theorem toBitVec_cmpunordsd (a b : UInt64) :
    (cmpunordsd a b).toBitVec = unordMask Format.binary64 a.toBitVec b.toBitVec := by
  unfold cmpunordsd unordMask
  have : F64.unordered ⟨a⟩ ⟨b⟩ = (Spec.cmp Format.binary64 a.toBitVec b.toBitVec == .unordered) :=
    rfl
  rw [this]; split
  · exact (by decide : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64)
  · rfl
theorem toBitVec_cmpunordss (a b : UInt32) :
    (cmpunordss a b).toBitVec = unordMask Format.binary32 a.toBitVec b.toBitVec := by
  unfold cmpunordss unordMask
  have : F32.unordered ⟨a⟩ ⟨b⟩ = (Spec.cmp Format.binary32 a.toBitVec b.toBitVec == .unordered) :=
    rfl
  rw [this]; split
  · exact (by decide : (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32)
  · rfl

theorem toBitVec_min64 (x y : UInt64) :
    (F64.min ⟨x⟩ ⟨y⟩).bits.toBitVec = (SSE.min Format.binary64 x.toBitVec y.toBitVec).1 := rfl
theorem toBitVec_max64 (x y : UInt64) :
    (F64.max ⟨x⟩ ⟨y⟩).bits.toBitVec = (SSE.max Format.binary64 x.toBitVec y.toBitVec).1 := rfl
theorem toBitVec_min32 (x y : UInt32) :
    (F32.min ⟨x⟩ ⟨y⟩).bits.toBitVec = (SSE.min Format.binary32 x.toBitVec y.toBitVec).1 := rfl
theorem toBitVec_max32 (x y : UInt32) :
    (F32.max ⟨x⟩ ⟨y⟩).bits.toBitVec = (SSE.max Format.binary32 x.toBitVec y.toBitVec).1 := rfl

theorem fminF64_eq_seq (a b : F64) :
    fminF64 a b = .ofBits (fminSeq Format.binary64 a.toBits b.toBits) := by
  apply F64.ext
  show (fminF64 a b).bits.toBitVec = fminSeq Format.binary64 a.bits.toBitVec b.bits.toBitVec
  simp only [fminF64, orpd, andpd, andnpd, UInt64.toBitVec_or, UInt64.toBitVec_and,
    UInt64.toBitVec_not, toBitVec_cmpunordsd, qnanBit64_eq,
    toBitVec_min64]
  rfl
theorem fmaxF64_eq_seq (a b : F64) :
    fmaxF64 a b = .ofBits (fmaxSeq Format.binary64 a.toBits b.toBits) := by
  apply F64.ext
  show (fmaxF64 a b).bits.toBitVec = fmaxSeq Format.binary64 a.bits.toBitVec b.bits.toBitVec
  simp only [fmaxF64, orpd, andpd, andnpd, UInt64.toBitVec_or, UInt64.toBitVec_and,
    UInt64.toBitVec_not, toBitVec_cmpunordsd, qnanBit64_eq,
    toBitVec_max64]
  rfl
theorem fminF32_eq_seq (a b : F32) :
    fminF32 a b = .ofBits (fminSeq Format.binary32 a.toBits b.toBits) := by
  apply F32.ext
  show (fminF32 a b).bits.toBitVec = fminSeq Format.binary32 a.bits.toBitVec b.bits.toBitVec
  simp only [fminF32, orps, andps, andnps, UInt32.toBitVec_or, UInt32.toBitVec_and,
    UInt32.toBitVec_not, toBitVec_cmpunordss, qnanBit32_eq,
    toBitVec_min32]
  rfl
theorem fmaxF32_eq_seq (a b : F32) :
    fmaxF32 a b = .ofBits (fmaxSeq Format.binary32 a.toBits b.toBits) := by
  apply F32.ext
  show (fmaxF32 a b).bits.toBitVec = fmaxSeq Format.binary32 a.bits.toBitVec b.bits.toBitVec
  simp only [fmaxF32, orps, andps, andnps, UInt32.toBitVec_or, UInt32.toBitVec_and,
    UInt32.toBitVec_not, toBitVec_cmpunordss, qnanBit32_eq,
    toBitVec_max32]
  rfl

/-- The `double` `fmin` sequence equals `C.Double.fmin` on every pair of values. -/
theorem fminF64_eq (a b : F64) : fminF64 a b = C.Double.fmin a b := by
  exact (fminF64_eq_seq a b).trans (congrArg F64.ofBits (fminSeq_eq Format.binary64_wf a.toBits b.toBits))
/-- The `double` `fmax` sequence equals `C.Double.fmax`. -/
theorem fmaxF64_eq (a b : F64) : fmaxF64 a b = C.Double.fmax a b := by
  exact (fmaxF64_eq_seq a b).trans (congrArg F64.ofBits (fmaxSeq_eq Format.binary64_wf a.toBits b.toBits))
/-- The `float` `fmin` sequence equals `C.Single.fmin`. -/
theorem fminF32_eq (a b : F32) : fminF32 a b = C.Single.fmin a b := by
  exact (fminF32_eq_seq a b).trans (congrArg F32.ofBits (fminSeq_eq Format.binary32_wf a.toBits b.toBits))
/-- The `float` `fmax` sequence equals `C.Single.fmax`. -/
theorem fmaxF32_eq (a b : F32) : fmaxF32 a b = C.Single.fmax a b := by
  exact (fmaxF32_eq_seq a b).trans (congrArg F32.ofBits (fmaxSeq_eq Format.binary32_wf a.toBits b.toBits))

end Consumer

end X86Float
