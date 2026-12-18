/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Policy
public import IEEEFloat.Fast.NatBits
public import IEEEFloat.Fast.Unpack
public import IEEEFloat.Fast.Cmp
public import IEEEFloat.Ref.Generic
public import IEEEFloat.Fast.NatDiv
public import IEEEFloat.Fast.NatSqrt

@[expose] public section

/-!
# The binary128 policy in integer arithmetic, for every format

The operations of `f128Policy` (`AArch64Float/F128/Policy.lean`) on the
fields of the encodings, in `Nat` arithmetic, for every well-formed format
(`addG`, `mulG`, `fmaG`, …, generic in the format so that the exhaustive
tests run the same code on tiny formats).  NaN selection, infinities,
zeros and invalid operations are decided on the fields; a finite result is
the `Nat` rounding core (`Fast.N.round`) of an exact product or of a
compressed sum (`Fast.N.sum2`).  No case calls the specification or the
reference implementation.

Each `…G_eq` proves the kernel equal to the reference implementation
`Ref.… f128Policy` (and so to the specification, `Ref.add_eq_spec` …) for every
well-formed format and rounding mode.
-/

namespace AArch64Float
namespace F128
namespace Fast

open IEEEFloat IEEEFloat.Fast.N
open AArch64Float.F128 (f128Policy f128SqrtPolicy softDefaultNaN selectNaN3)

variable {f : Format}

/-! ## The policy's NaN rules on the fields -/

/-- Quiet a NaN (`Bits.quiet`). -/
@[inline] def quietG (f : Format) (a : Bits f) : Bits f := a ||| BitVec.ofNat f.width (2 ^ (f.fracBits - 1))

theorem quietG_eq (a : Bits f) : quietG f a = Bits.quiet a := rfl

/-- The default NaN of the routines, `0x7FFF_FFFF…`. -/
@[inline] def dfltG (f : Format) : Bits f :=
  BitVec.ofNat f.width (fields (NC.of f) false (NC.of f).maxBE (NC.of f).fracMask)

theorem dfltG_eq : dfltG f = softDefaultNaN f := by
  unfold dfltG softDefaultNaN; rw [encode_eq_encodeFields, encodeFields, fields_eq]; rfl

/-- An infinity. -/
@[inline] def infG (f : Format) (s : Bool) : Bits f := BitVec.ofNat f.width (fields (NC.of f) s (NC.of f).maxBE 0)

theorem infG_eq (s : Bool) : infG f s = Spec.inf f s := inf_eq s

/-- `selectNaN false [a, b]` from the operands' classes (`sa`, `sb`
signalling, `na` a NaN). -/
@[inline] def nan2G (f : Format) (a b : Bits f) (sa na sb : Bool) : Bits f × Flags :=
  if sa then (quietG f a, { invalid := true }) else if sb then (quietG f b, { invalid := true })
  else if na then (quietG f a, {}) else (quietG f b, {})

theorem snan_nan {a : Bits f} (h : a.isSNaN = true) : a.isNaN = true := by
  rw [isSNaN_eq] at h; simp only [Bool.and_eq_true] at h; exact h.1

private theorem selectNaN2_some (a b : Bits f) (h : (a.isNaN || b.isNaN) = true) :
    selectNaN false [a, b] = some (nan2G f a b a.isSNaN a.isNaN b.isSNaN) := by
  unfold selectNaN nan2G processNaN
  cases hsa : a.isSNaN <;> cases hsb : b.isSNaN <;> cases hna : a.isNaN <;> cases hnb : b.isNaN <;>
    simp_all [List.find?, quietG_eq] <;> (try simp [snan_nan hsa] at hna) <;> (try simp [snan_nan hsb] at hnb)

theorem selectNaN2_none (a b : Bits f) (h : (a.isNaN || b.isNaN) = false) :
    selectNaN false [a, b] = none := by
  simp only [Bool.or_eq_false_iff] at h
  have h1 : a.isSNaN = false := by cases hs : a.isSNaN; rfl; simp [snan_nan hs] at h
  have h2 : b.isSNaN = false := by cases hs : b.isSNaN; rfl; simp [snan_nan hs] at h
  unfold selectNaN; simp [List.find?, h1, h2, h.1, h.2]

private theorem selectNaN1_some (a : Bits f) (h : a.isNaN = true) :
    selectNaN false [a] = some (nan2G f a a a.isSNaN a.isNaN a.isSNaN) := by
  unfold selectNaN nan2G processNaN
  cases hsa : a.isSNaN <;> simp_all [List.find?, quietG_eq]

theorem selectNaN1_none (a : Bits f) (h : a.isNaN = false) : selectNaN false [a] = none := by
  have h1 : a.isSNaN = false := by cases hs : a.isSNaN; rfl; simp [snan_nan hs] at h
  unfold selectNaN; simp [List.find?, h1, h]

/-! ## Facts about the fields and the policy -/

theorem decode_nan {a : Bits f} (h : a.isNaN = true) : decode a = .nan a.sign a.frac := by
  rw [isNaN_eq] at h; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rw [decode_fields, ite_eq_left h.1, ite_eq_right h.2]

theorem frac_zero_of_max {a : Bits f} (hn : a.isNaN = false) (h : a.bexp = f.maxBExp) : a.frac = 0 := by
  rw [isNaN_eq] at hn; simp [h] at hn; exact hn

private theorem decode_inf' {a : Bits f} (hn : a.isNaN = false) (h : a.bexp = f.maxBExp) :
    decode a = .inf a.sign := by
  rw [decode_fields, ite_eq_left h, ite_eq_left (frac_zero_of_max hn h)]

theorem decode_fin {a : Bits f} (h : a.bexp ≠ f.maxBExp) : decode a = .finite a.sign a.bexp a.frac := by
  rw [decode_fields, ite_eq_right h]

theorem unpack2_f128 {α : Type} (a b : Bits f) (k : Bits f → Bits f → α × Flags) :
    f128Policy.unpack2 a b k = k a b := rfl
theorem unpack1_f128 {α : Type} (a : Bits f) (k : Bits f → α × Flags) :
    f128Policy.unpack1 a k = k a := rfl
theorem unpack3_f128 {α : Type} (a b c : Bits f) (k : Bits f → Bits f → Bits f → α × Flags) :
    f128Policy.unpack3 a b c k = k a b c := rfl
theorem nan2_f128 (a b : Bits f) : f128Policy.nan.nan2 a b = selectNaN false [a, b] := rfl
theorem nan1_f128 (a : Bits f) : f128Policy.nan.nan1 a = selectNaN false [a] := rfl
theorem nan3_f128 (a b c : Bits f) : f128Policy.nan.nan3 a b c = selectNaN3 a b c := rfl
theorem denormalFlag_f128 (l : List (Bits f)) : f128Policy.denormalFlag f l = {} := rfl
private theorem invalid_f128 : f128Policy.invalid f = (dfltG f, { invalid := true }) := by
  rw [dfltG_eq]; rfl
private theorem rounds_f128 : Rounds f128Policy f := ⟨rfl, rfl, rfl⟩

private theorem sumExact_fields (sa : Bool) (ea ma : Nat) (sb : Bool) (eb mb : Nat) :
    Ref.sumExact f (.finite sa ea ma) (.finite sb eb mb) =
      (sumI sa (sigN (NC.of f) ea ma) (qexpN (NC.of f) ea) sb (sigN (NC.of f) eb mb) (qexpN (NC.of f) eb),
        min (qexpN (NC.of f) ea) (qexpN (NC.of f) eb)) := by
  rw [qexpN_eq sa ea ma, qexpN_eq sb eb mb, sigN_eq sa ea ma, sigN_eq sb eb mb]
  rfl

theorem isZero_finite (s : Bool) (be m : Nat) :
    (Value.finite s be m : Value f).isZero = (be == 0 && m == 0) := by
  unfold Value.isZero Value.cls
  by_cases h1 : be = 0 <;> by_cases h2 : m = 0 <;> simp [h1, h2, Bool.beq_eq_decide_eq]

theorem isZero_inf (s : Bool) : (Value.inf s : Value f).isZero = false := rfl

/-! ## Addition and subtraction -/

/-- `a + b` (`negB = false`) or `a - b` (`negB = true`) under `f128Policy`,
from the signs, biased exponents and fractions of `a` and `b`; the
encodings themselves are thunks, evaluated only for a NaN result. -/
@[inline] def addF (f : Format) (rm : RoundingMode) (negB : Bool) (a b : Unit → Bits f)
    (sa : Bool) (ea ma : Nat) (sb' : Bool) (eb mb : Nat) : Bits f × Flags :=
  let C := NC.of f
  let sb := sb' != negB
  if isNaNF C ea ma || isNaNF C eb mb then
    nan2G f (a ()) (b ()) (isSNaNF C ea ma) (isNaNF C ea ma) (isSNaNF C eb mb)
  else if ea = C.maxBE then
    if eb = C.maxBE ∧ sa ≠ sb then (dfltG f, { invalid := true }) else (infG f sa, {})
  else if eb = C.maxBE then (infG f sb, {})
  else
    let zs := if ea = 0 ∧ ma = 0 ∧ eb = 0 ∧ mb = 0 ∧ sa = sb then sa else rm == .down
    finish f rm (sum2 f.p sa (sigN C ea ma) (qexpN C ea) sb (sigN C eb mb) (qexpN C eb)) zs

/-- `a + b` (`negB = false`) or `a - b` (`negB = true`) under `f128Policy`. -/
@[inline] def addG (f : Format) (rm : RoundingMode) (negB : Bool) (a b : Bits f) : Bits f × Flags :=
  let C := NC.of f
  addF f rm negB (fun _ => a) (fun _ => b) (signN C a.toNat) (bexpN C a.toNat) (fracN C a.toNat)
    (signN C b.toNat) (bexpN C b.toNat) (fracN C b.toNat)

theorem addG_eq (hf : f.WF) (rm : RoundingMode) (negB : Bool) (a b : Bits f) :
    addG f rm negB a b = (if negB then Ref.sub f128Policy f rm a b else Ref.add f128Policy f rm a b) := by
  have hp : 1 ≤ f.p := by have := hf.2; lia
  unfold addG addF
  simp only [bexpN_eq, fracN_eq, signN_eq, isNaNF_eq, isSNaNF_eq, maxBE_eq]
  by_cases hn : (a.isNaN || b.isNaN) = true
  · rw [ite_eq_left hn]
    cases negB <;> simp only [Ref.add, Ref.sub, unpack2_f128, Bool.false_eq_true, ite_true, ite_false,
      nan2_f128, selectNaN2_some a b hn]
  · rw [ite_eq_right hn]
    have hn' : (a.isNaN || b.isNaN) = false := by simpa using hn
    have hsel := selectNaN2_none a b hn'
    simp only [Bool.or_eq_false_iff] at hn'
    obtain ⟨hna, hnb⟩ := hn'
    have hI := invalid_f128 (f := f)
    cases negB <;> simp only [Ref.add, Ref.sub, unpack2_f128, Bool.false_eq_true, ite_true, ite_false,
      nan2_f128, hsel]
    all_goals
      by_cases ha : a.bexp = f.maxBExp <;> by_cases hb : b.bexp = f.maxBExp
      · rw [decode_inf' hna ha, decode_inf' hnb hb]
        simp only [ha, hb, true_and, ite_true, hI, infG_eq]
        cases a.sign <;> cases b.sign <;> simp
      · rw [decode_inf' hna ha, decode_fin hb]
        simp [ha, hb, denormalFlag_f128, infG_eq]
      · rw [decode_fin ha, decode_inf' hnb hb]
        simp [ha, hb, denormalFlag_f128, infG_eq]
      · rw [decode_fin ha, decode_fin hb]
        simp only [ha, hb, ite_false, denormalFlag_f128, Flags.or_empty, sumExact_fields,
          finish_eq f128Policy rounds_f128 hp, Spec.sumZeroSign, isZero_finite, Value.sign,
          Bool.bne_false, Bool.bne_true]
        have e : ∀ s : Bool, (if a.bexp = 0 ∧ a.frac = 0 ∧ b.bexp = 0 ∧ b.frac = 0 ∧ a.sign = s then a.sign
            else rm == .down) = (if (a.bexp == 0 && a.frac == 0 && (b.bexp == 0 && b.frac == 0) &&
              a.sign == s) = true then a.sign else rm == .down) := by
          intro s; congr 1; simp [and_assoc]
        rw [e]

/-! ## Multiplication -/

theorem isZero_dec (hf : f.WF) (a : Bits f) : (decode a).isZero = (a.bexp == 0 && a.frac == 0) := by
  have h0 : (0 : Nat) ≠ f.maxBExp := Bits.zero_ne_maxBExp (by have := hf.1; lia)
  rw [decode_fields]
  by_cases h1 : a.bexp = f.maxBExp
  · have : (a.bexp == 0) = false := by simp; lia
    rw [ite_eq_left h1, this]; split
    · rfl
    · simp only [Value.isZero, Value.cls, Bool.false_and]; split <;> rfl
  · rw [ite_eq_right h1, isZero_finite]

theorem isInf_dec (a : Bits f) : (decode a).isInf = (a.bexp == f.maxBExp && a.frac == 0) := by
  rw [decode_fields]
  by_cases h1 : a.bexp = f.maxBExp <;> by_cases h2 : a.frac = 0 <;> simp [h1, h2, Value.isInf]

/-- `a * b` under `f128Policy`, from the fields of `a` and `b`. -/
@[inline] def mulF (f : Format) (rm : RoundingMode) (a b : Unit → Bits f)
    (sa : Bool) (ea ma : Nat) (sb : Bool) (eb mb : Nat) : Bits f × Flags :=
  let C := NC.of f
  let s := sa != sb
  if isNaNF C ea ma || isNaNF C eb mb then
    nan2G f (a ()) (b ()) (isSNaNF C ea ma) (isNaNF C ea ma) (isSNaNF C eb mb)
  else if ea = C.maxBE then
    if eb = 0 ∧ mb = 0 then (dfltG f, { invalid := true }) else (infG f s, {})
  else if eb = C.maxBE then
    if ea = 0 ∧ ma = 0 then (dfltG f, { invalid := true }) else (infG f s, {})
  else roundOr f rm s (sigN C ea ma * sigN C eb mb) (qexpN C ea + qexpN C eb) s

/-- `a * b` under `f128Policy`. -/
@[inline] def mulG (f : Format) (rm : RoundingMode) (a b : Bits f) : Bits f × Flags :=
  let C := NC.of f
  mulF f rm (fun _ => a) (fun _ => b) (signN C a.toNat) (bexpN C a.toNat) (fracN C a.toNat)
    (signN C b.toNat) (bexpN C b.toNat) (fracN C b.toNat)

theorem mulG_eq (hf : f.WF) (rm : RoundingMode) (a b : Bits f) :
    mulG f rm a b = Ref.mul f128Policy f rm a b := by
  unfold mulG mulF Ref.mul
  simp only [bexpN_eq, fracN_eq, signN_eq, isNaNF_eq, isSNaNF_eq, maxBE_eq, unpack2_f128, nan2_f128]
  by_cases hn : (a.isNaN || b.isNaN) = true
  · rw [ite_eq_left hn, selectNaN2_some a b hn]
  · rw [ite_eq_right hn]
    have hn' : (a.isNaN || b.isNaN) = false := by simpa using hn
    rw [selectNaN2_none a b hn']
    simp only [Bool.or_eq_false_iff] at hn'
    obtain ⟨hna, hnb⟩ := hn'
    have hI := invalid_f128 (f := f)
    simp only
    by_cases ha : a.bexp = f.maxBExp <;> by_cases hb : b.bexp = f.maxBExp
    · rw [decode_inf' hna ha, decode_inf' hnb hb]
      have : f.maxBExp ≠ 0 := by have := Bits.zero_ne_maxBExp (f := f) (by have := hf.1; lia); lia
      simp [ha, hb, this, isZero_inf, infG_eq, denormalFlag_f128]
    · rw [decode_inf' hna ha, decode_fin hb]
      simp only [ha, hb, ite_true, isZero_finite, hI, denormalFlag_f128, infG_eq]
      by_cases h : b.bexp = 0 ∧ b.frac = 0 <;> simp [h]
    · rw [decode_fin ha, decode_inf' hnb hb]
      simp only [ha, hb, ite_true, ite_false, isZero_finite, hI, denormalFlag_f128, infG_eq]
      by_cases h : a.bexp = 0 ∧ a.frac = 0 <;> simp [h]
    · rw [decode_fin ha, decode_fin hb]
      simp only [ha, hb, ite_false, denormalFlag_f128, Flags.or_empty,
        roundOr_eq f128Policy rounds_f128, ← sigN_eq, ← qexpN_eq]

/-! ## Division and square root -/

/-- `a / b` under `f128Policy`, from the fields of `a` and `b`. -/
@[inline] def divF (f : Format) (rm : RoundingMode) (a b : Unit → Bits f)
    (sa : Bool) (ea ma : Nat) (sb : Bool) (eb mb : Nat) : Bits f × Flags :=
  let C := NC.of f
  let s := sa != sb
  if isNaNF C ea ma || isNaNF C eb mb then
    nan2G f (a ()) (b ()) (isSNaNF C ea ma) (isNaNF C ea ma) (isSNaNF C eb mb)
  else if ea = C.maxBE then
    if eb = C.maxBE then (dfltG f, { invalid := true }) else (infG f s, {})
  else if eb = C.maxBE then (BitVec.ofNat f.width (fields C s 0 0), {})
  else if eb = 0 ∧ mb = 0 then
    if ea = 0 ∧ ma = 0 then (dfltG f, { invalid := true }) else (infG f s, { divByZero := true })
  else
    let r := divCompress f.p (sigN C ea ma) (sigN C eb mb) (qexpN C ea - qexpN C eb)
    roundOr f rm s r.1 r.2 s

theorem sigN_pos {be m : Nat} (h : ¬(be = 0 ∧ m = 0)) : 0 < sigN (NC.of f) be m := by
  unfold sigN; simp only [NC.of_hidden]
  by_cases hb : be = 0
  · simp only [hb, ↓reduceIte] at *; lia
  · simp only [hb, ↓reduceIte]; have := Nat.two_pow_pos f.fracBits; lia

/-- `a / b` under `f128Policy`. -/
@[inline] def divG (f : Format) (rm : RoundingMode) (a b : Bits f) : Bits f × Flags :=
  let C := NC.of f
  divF f rm (fun _ => a) (fun _ => b) (signN C a.toNat) (bexpN C a.toNat) (fracN C a.toNat)
    (signN C b.toNat) (bexpN C b.toNat) (fracN C b.toNat)

theorem divG_eq (hf : f.WF) (rm : RoundingMode) (a b : Bits f) :
    divG f rm a b = Ref.div f128Policy f rm a b := by
  unfold divG divF Ref.div
  simp only [bexpN_eq, fracN_eq, signN_eq, isNaNF_eq, isSNaNF_eq, maxBE_eq, unpack2_f128, nan2_f128]
  by_cases hn : (a.isNaN || b.isNaN) = true
  · rw [ite_eq_left hn, selectNaN2_some a b hn]
  · rw [ite_eq_right hn]
    have hn' : (a.isNaN || b.isNaN) = false := by simpa using hn
    rw [selectNaN2_none a b hn']
    simp only [Bool.or_eq_false_iff] at hn'
    obtain ⟨hna, hnb⟩ := hn'
    have hI := invalid_f128 (f := f)
    simp only
    by_cases ha : a.bexp = f.maxBExp <;> by_cases hb : b.bexp = f.maxBExp
    · rw [decode_inf' hna ha, decode_inf' hnb hb]
      simp [ha, hb, hI]
    · rw [decode_inf' hna ha, decode_fin hb]
      simp [ha, hb, infG_eq, denormalFlag_f128]
    · rw [decode_fin ha, decode_inf' hnb hb]
      simp [ha, hb, denormalFlag_f128, Spec.zero, zero_eq, Value.zero]
    · rw [decode_fin ha, decode_fin hb]
      simp only [ha, hb, ite_false, isZero_finite, Bool.and_eq_true, beq_iff_eq, hI, infG_eq]
      by_cases hz : b.bexp = 0 ∧ b.frac = 0
      · simp only [hz]
        by_cases hz' : a.bexp = 0 ∧ a.frac = 0 <;> simp [hz']
      · simp only [hz, ite_false, denormalFlag_f128, Flags.or_empty]
        have hy := sigN_pos (f := f) hz
        rw [roundOr_eq f128Policy rounds_f128, ← sigN_eq, ← sigN_eq, ← qexpN_eq, ← qexpN_eq]
        by_cases hx : a.bexp = 0 ∧ a.frac = 0
        · have h0 : sigN (NC.of f) a.bexp a.frac = 0 := by
            unfold sigN; simp [hx.1, hx.2]
          have hc : (divCompress f.p 0 (sigN (NC.of f) b.bexp b.frac)
              (qexpN (NC.of f) a.bexp - qexpN (NC.of f) b.bexp)).1 = 0 := by
            rw [divCompress_fst, rto_zero_iff]; simp
          simp [h0, hc]
        · have hx' := sigN_pos (f := f) hx
          have hc := divCompress_ge f.p _ _ (qexpN (NC.of f) a.bexp - qexpN (NC.of f) b.bexp) hx' hy
          have hc0 : (divCompress f.p (sigN (NC.of f) a.bexp a.frac) (sigN (NC.of f) b.bexp b.frac)
              (qexpN (NC.of f) a.bexp - qexpN (NC.of f) b.bexp)).1 ≠ 0 := by
            have := Nat.two_pow_pos (f.p + 1); lia
          rw [ite_eq_right hc0, ite_eq_right (by lia), divCompress_spec f128Policy f rm _ f.p _ _ _ hy
            (by have := hf.2; lia) (Nat.le_refl _)]

/-- The default NaN of `sqrtl` (`AArch64Float.defaultNaN`). -/
@[inline] def dfltS (f : Format) : Bits f :=
  BitVec.ofNat f.width (fields (NC.of f) false (NC.of f).maxBE (NC.of f).qbit)

private theorem dfltS_eq : dfltS f = AArch64Float.defaultNaN f := by
  unfold dfltS AArch64Float.defaultNaN; rw [encode_eq_encodeFields, encodeFields, fields_eq]; rfl

/-- `sqrt a` under `f128SqrtPolicy`.  The positive finite case runs the
guard-free kernel `sqrtPosCoreN`, which is exact when the format's
subnormals reach far enough (`sqrtG_eq`; binary128 qualifies).  It reads
the fields of `a`, and evaluates the thunk `a` only for a NaN or a zero. -/
@[inline] def sqrtF (f : Format) (rm : RoundingMode) (a : Unit → Bits f) (sa : Bool) (ea ma : Nat) : Bits f × Flags :=
  let C := NC.of f
  if isNaNF C ea ma then nan2G f (a ()) (a ()) (isSNaNF C ea ma) (isNaNF C ea ma) (isSNaNF C ea ma)
  else if ea = C.maxBE then
    if sa then (dfltS f, { invalid := true }) else (infG f false, {})
  else if ea = 0 ∧ ma = 0 then (a (), {})
  else if sa then (dfltS f, { invalid := true })
  else sqrtPosCoreN f rm (sigN C ea ma) (qexpN C ea)

/-- `sqrt a` under `f128SqrtPolicy`. -/
@[inline] def sqrtG (f : Format) (rm : RoundingMode) (a : Bits f) : Bits f × Flags :=
  let C := NC.of f
  sqrtF f rm (fun _ => a) (signN C a.toNat) (bexpN C a.toNat) (fracN C a.toNat)

theorem sqrtG_eq (hf : f.WF) (hr : (f.fracBits : Int) ≤ -f.emin) (rm : RoundingMode) (a : Bits f) :
    sqrtG f rm a = Ref.sqrt f128SqrtPolicy f rm a := by
  unfold sqrtG sqrtF Ref.sqrt
  simp only [bexpN_eq, fracN_eq, signN_eq, isNaNF_eq, isSNaNF_eq, maxBE_eq]
  have hI : f128SqrtPolicy.invalid f = (dfltS f, { invalid := true }) := by rw [dfltS_eq]; rfl
  have hD : ∀ l, f128SqrtPolicy.denormalFlag f l = {} := fun _ => rfl
  have hU : ∀ {α : Type} (k : Bits f → α × Flags), f128SqrtPolicy.unpack1 a k = k a := fun _ => rfl
  have hN : f128SqrtPolicy.nan.nan1 a = selectNaN false [a] := rfl
  rw [hU, hN]
  by_cases hn : a.isNaN = true
  · rw [ite_eq_left hn, selectNaN1_some a hn]
  · have hn' : a.isNaN = false := by simpa using hn
    rw [ite_eq_right hn, selectNaN1_none a hn']
    simp only
    by_cases ha : a.bexp = f.maxBExp
    · rw [decode_inf' hn' ha]
      cases hs : a.sign <;> simp [ha, hI, infG_eq]
    · rw [decode_fin ha]
      simp only [ha, ite_false, isZero_finite, Bool.and_eq_true, beq_iff_eq]
      by_cases hz : a.bexp = 0 ∧ a.frac = 0
      · simp [hz]
      · simp only [hz, ite_false, Value.sign, hI, hD, Flags.or_empty]
        cases hs : a.sign
        · simp only [Bool.false_eq_true, ite_false]
          have hbe : a.bexp < f.maxBExp := by
            have : a.bexp < 2 ^ f.e := Nat.mod_lt _ (Nat.two_pow_pos _)
            unfold Format.maxBExp at ha ⊢; lia
          have hm : a.frac < 2 ^ f.fracBits := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hz' : a.bexp ≠ 0 ∨ a.frac ≠ 0 := by
            by_cases h : a.bexp = 0
            · exact Or.inr (fun h' => hz ⟨h, h'⟩)
            · exact Or.inl h
          have hok := sqrtOk_of f hf hr false a.bexp a.frac hbe hm hz'
          rw [sigN_eq false, qexpN_eq false a.bexp a.frac]
          exact sqrtPosCoreN_eq f128SqrtPolicy f rm _ _ hok
        · simp

/-! ## Fused multiply-add -/

/-- `selectNaN3 x y z` from the operands' classes. -/
@[inline] def nan3G (f : Format) (x y z : Bits f) (snx sny snz nx ny : Bool) : Bits f × Flags :=
  if snz then (quietG f z, { invalid := true }) else if snx then (quietG f x, { invalid := true })
  else if sny then (quietG f y, { invalid := true })
  else if nx then (quietG f x, {}) else if ny then (quietG f y, {}) else (quietG f z, {})

private theorem selectNaN3_some (x y z : Bits f) (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    selectNaN3 x y z = some (nan3G f x y z x.isSNaN y.isSNaN z.isSNaN x.isNaN y.isNaN) := by
  unfold selectNaN3 nan3G processNaN
  cases hsx : x.isSNaN <;> cases hsy : y.isSNaN <;> cases hsz : z.isSNaN <;>
    cases hnx : x.isNaN <;> cases hny : y.isNaN <;> cases hnz : z.isNaN <;>
    simp_all [List.find?, quietG_eq] <;>
    first | (simp [snan_nan hsx] at hnx) | (simp [snan_nan hsy] at hny) | (simp [snan_nan hsz] at hnz)

theorem selectNaN3_none (x y z : Bits f) (h : (x.isNaN || y.isNaN || z.isNaN) = false) :
    selectNaN3 x y z = none := by
  simp only [Bool.or_eq_false_iff] at h
  have h1 : x.isSNaN = false := by cases hs : x.isSNaN; rfl; simp [snan_nan hs] at h
  have h2 : y.isSNaN = false := by cases hs : y.isSNaN; rfl; simp [snan_nan hs] at h
  have h3 : z.isSNaN = false := by cases hs : z.isSNaN; rfl; simp [snan_nan hs] at h
  unfold selectNaN3; simp [List.find?, h1, h2, h3, h.1.1, h.1.2, h.2]

/-- `fmal(x, y, z) = x * y + z` under `f128Policy`, from the fields of `x`,
`y` and `z`. -/
@[inline] def fmaF (f : Format) (rm : RoundingMode) (x y z : Unit → Bits f)
    (sx : Bool) (ex mx : Nat) (sy : Bool) (ey my : Nat) (sz : Bool) (ez mz : Nat) : Bits f × Flags :=
  let C := NC.of f
  let nx := isNaNF C ex mx
  let ny := isNaNF C ey my
  let nz := isNaNF C ez mz
  let ix := ex == C.maxBE && mx == 0
  let iy := ey == C.maxBE && my == 0
  let iz := ez == C.maxBE && mz == 0
  let zeroInf := (ex == 0 && mx == 0 && iy) || (ix && (ey == 0 && my == 0))
  if nx || ny || nz then
    if zeroInf && (nz && !isSNaNF C ez mz) && !nx && !ny then (dfltG f, { invalid := true })
    else nan3G f (x ()) (y ()) (z ()) (isSNaNF C ex mx) (isSNaNF C ey my) (isSNaNF C ez mz) nx ny
  else if zeroInf then (dfltG f, { invalid := true })
  else
    let ps := sx != sy
    if ix || iy then
      if iz && sz != ps then (dfltG f, { invalid := true }) else (infG f ps, {})
    else if iz then (infG f sz, {})
    else
      let P := sigN C ex mx * sigN C ey my
      let zs := if P = 0 ∧ (ez = 0 ∧ mz = 0) ∧ ps = sz then ps else rm == .down
      finish f rm (sum2 f.p ps P (qexpN C ex + qexpN C ey) sz (sigN C ez mz) (qexpN C ez)) zs

theorem sgn_eq' (s : Bool) (P : Nat) : (if s then -1 else 1) * (P : Int) = sgn s P := by
  unfold sgn; cases s <;> simp

private theorem sint_fin (s : Bool) (be m : Nat) :
    Ref.sint f (Value.finite s be m) = sgn s (sigN (NC.of f) be m) := by
  unfold Ref.sint sgn; rw [sigN_eq s be m]; rfl

/-- `fmal(x, y, z) = x * y + z` under `f128Policy`. -/
@[inline] def fmaG (f : Format) (rm : RoundingMode) (x y z : Bits f) : Bits f × Flags :=
  let C := NC.of f
  fmaF f rm (fun _ => x) (fun _ => y) (fun _ => z) (signN C x.toNat) (bexpN C x.toNat) (fracN C x.toNat)
    (signN C y.toNat) (bexpN C y.toNat) (fracN C y.toNat) (signN C z.toNat) (bexpN C z.toNat) (fracN C z.toNat)

theorem fmaG_eq (hf : f.WF) (rm : RoundingMode) (x y z : Bits f) :
    fmaG f rm x y z = Ref.fma f128Policy f rm x y z := by
  have hp : 1 ≤ f.p := by have := hf.2; lia
  have h0 : (0 : Nat) ≠ f.maxBExp := Bits.zero_ne_maxBExp (by have := hf.1; lia)
  unfold fmaG fmaF Ref.fma
  simp only [bexpN_eq, fracN_eq, signN_eq, isNaNF_eq, isSNaNF_eq, maxBE_eq, unpack3_f128, nan3_f128,
    isZero_dec hf, isInf_dec, IEEEFloat.Ref.decode_sign, isQNaN_eq]
  have hI := invalid_f128 (f := f)
  by_cases hn : (x.isNaN || y.isNaN || z.isNaN) = true
  · rw [ite_eq_left hn, selectNaN3_some x y z hn]
    simp only [hI]
    have : f128Policy.fmaZeroInfQNaN = true := rfl
    rw [this]
    split <;> rename_i h <;> simp only [Bool.true_and, cond] <;> split <;> simp_all
  · rw [ite_eq_right hn]
    have hn' : (x.isNaN || y.isNaN || z.isNaN) = false := by simpa using hn
    rw [selectNaN3_none x y z hn']
    simp only [Bool.or_eq_false_iff] at hn'
    obtain ⟨⟨hnx, hny⟩, hnz⟩ := hn'
    simp only [hI]
    split
    · rfl
    rename_i hzi
    split
    · simp [infG_eq, denormalFlag_f128]
    · split
      · simp [infG_eq, denormalFlag_f128]
      · rename_i hxy hz
        have fin : ∀ a : Bits f, a.isNaN = false → (a.bexp == f.maxBExp && a.frac == 0) = false →
            a.bexp ≠ f.maxBExp := by
          intro a hna h ha
          rw [ha, frac_zero_of_max hna ha] at h; simp at h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hxy hz
        rw [decode_fin (fin x hnx hxy.1), decode_fin (fin y hny hxy.2), decode_fin (fin z hnz (by simpa using hz))]
        simp only [← sigN_eq, ← qexpN_eq, sgn_eq', sint_fin, denormalFlag_f128, Flags.or_empty]
        rw [← sumI, finish_eq f128Policy rounds_f128 hp]
        congr 1
        simp [sgn_eq_zero, and_assoc]

/-! ## Conversions between formats -/

/-- Conversion from `src` to `dst` under `f128Policy` of the value with
sign `s`, biased exponent `e` and fraction `m` (NaNs by `convertNaN false`:
the fraction shifted, the quiet bit set). -/
@[inline] def convFields (src dst : Format) (rm : RoundingMode) (s : Bool) (e m : Nat) : Bits dst × Flags :=
  let Cs := NC.of src
  let Cd := NC.of dst
  if e = Cs.maxBE then
    if m = 0 then (infG dst s, {})
    else
      let m' := if Cs.fb ≤ Cd.fb then m <<< (Cd.fb - Cs.fb) else m >>> (Cs.fb - Cd.fb)
      (BitVec.ofNat dst.width (fields Cd s Cd.maxBE (m' ||| Cd.qbit)), { invalid := isSNaNF Cs e m })
  else roundOr dst rm s (sigN Cs e m) (qexpN Cs e) s

/-- Rounding `p · 2^k` is rounding the round-to-odd quotient of `p` by
`2^s` at `2^(k+s)`, when that quotient keeps more than `f.p + 1` bits. -/
theorem roundB_rto (rm : RoundingMode) (neg : Bool) (p s : Nat) (k : Int) (hp : 1 ≤ f.p)
    (hc : 2 ^ (f.p + 1) ≤ IEEEFloat.Fast.rto p (2 ^ s)) :
    roundB f rm neg p k = roundB f rm neg (IEEEFloat.Fast.rto p (2 ^ s)) (k + s) := by
  have hc0 : 0 < IEEEFloat.Fast.rto p (2 ^ s) := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hc
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; rw [IEEEFloat.Fast.rto_eq] at hc0; simp at hc0
    · exact h
  rw [roundB_eq f128Policy rounds_f128 rm neg p k hp0, roundB_eq f128Policy rounds_f128 rm neg _ _ hc0]
  apply IEEEFloat.Fast.roundBitsP_of_rto f128Policy f rm neg p 1 _ k (k + s) (by decide) hp
  · unfold IEEEFloat.Fast.rtoAt; rw [IEEEFloat.Fast.scale_eq]
    have h1 : (k - (k + s)).toNat = 0 := by lia
    have h2 : (-(k - (k + s))).toNat = s := by lia
    rw [h1, h2]; simp
  · left; exact hc

/-- Conversion from `src` to `dst`: `convFields` on the sign, biased
exponent and fraction of `a`. -/
@[inline] def convG (src dst : Format) (rm : RoundingMode) (a : Bits src) : Bits dst × Flags :=
  let Cs := NC.of src
  convFields src dst rm (signN Cs a.toNat) (bexpN Cs a.toNat) (fracN Cs a.toNat)

theorem convG_eq (src dst : Format) (rm : RoundingMode) (a : Bits src) :
    convG src dst rm a = Ref.convert f128Policy rm src dst a := by
  unfold convG convFields Ref.convert
  have hh : f128Policy.convertHook rm src dst a = none := rfl
  rw [hh]
  simp only [bexpN_eq, fracN_eq, signN_eq, maxBE_eq, unpack1_f128]
  by_cases he : a.bexp = src.maxBExp
  · rw [ite_eq_left he]
    by_cases hm : a.frac = 0
    · rw [ite_eq_left hm, decode_fields, ite_eq_left he, ite_eq_left hm, infG_eq]; rfl
    · rw [ite_eq_right hm, decode_fields, ite_eq_left he, ite_eq_right hm]
      have hc : f128Policy.nan.convert src dst a = AArch64Float.convertNaN false src dst a := rfl
      rw [hc]
      unfold AArch64Float.convertNaN
      simp only [Bool.cond_false, encode_eq_encodeFields, encodeFields, ← fields_eq, NC.of_fb, NC.of_qbit,
        Value.quietBit, isSNaNF_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  · rw [ite_eq_right he, decode_fin he]
    simp only [roundOr_eq f128Policy rounds_f128, ← sigN_eq, ← qexpN_eq, Value.sign]
    have hd : f128Policy.denormalValue (Value.finite a.sign a.bexp a.frac : Value src) = {} := rfl
    rw [hd, Flags.or_empty]

/-! ## Integers to floating point -/

/-- `n` rounded to `f` under `f128Policy` (an exact zero is `+0`). -/
@[inline] def ofIntG (f : Format) (rm : RoundingMode) (n : Int) : Bits f × Flags :=
  roundOr f rm (decide (n < 0)) n.natAbs 0 false

theorem ofIntG_eq (rm : RoundingMode) (n : Int) : ofIntG f rm n = Ref.ofInt f128Policy f rm n := by
  unfold ofIntG Ref.ofInt Ref.finiteIntP
  rw [roundOr_eq f128Policy rounds_f128]
  by_cases h : n = 0
  · subst h; simp
  · have : n.natAbs ≠ 0 := by lia
    simp [h, this]

/-! ## Floating point to integers, truncating -/

/-- The truncation (toward zero) of the value with sign `s`, biased exponent
`e` and fraction `m`, and whether it is exact; `none` for a NaN or an
infinity, and for a magnitude of `2^(w+1)` or more (which no `w`-bit integer
reaches), which is never formed. -/
@[inline] def truncFields (f : Format) (w : Nat) (s : Bool) (e m : Nat) : Option (Int × Bool) :=
  let C := NC.of f
  if e = C.maxBE then none else
  let sig := sigN C e m
  let q := qexpN C e
  if 0 ≤ q then
    if sig ≠ 0 ∧ (w : Int) < q then none
    else
      let n := sig <<< q.toNat
      some (if s then -(n : Int) else n, true)
  else
    let n := sig >>> (-q).toNat
    some (if s then -(n : Int) else n, if n = 0 then sig == 0 else n <<< (-q).toNat == sig)

/-- `truncFields` on the sign, biased exponent and fraction of `a`. -/
@[inline] def truncCore (f : Format) (w : Nat) (a : Bits f) : Option (Int × Bool) :=
  let C := NC.of f
  truncFields f w (signN C a.toNat) (bexpN C a.toNat) (fracN C a.toNat)

theorem roundIntI_fin (s : Bool) (be m : Nat) :
    Ref.roundIntI f .towardZero (Value.finite s be m) =
      (let sig := sigN (NC.of f) be m
       let q := qexpN (NC.of f) be
       let n := if 0 ≤ q then sig * 2 ^ q.toNat else sig / 2 ^ (-q).toNat
       if s then -(n : Int) else n) := by
  unfold Ref.roundIntI
  rw [← sigN_eq s be m, ← qexpN_eq s be m, IEEEFloat.Fast.scale_eq]
  simp only [Value.sign]
  have e : ∀ N D, (Ref.roundDiv .towardZero s N D).1 = N / D := fun _ _ => rfl
  simp only [e]
  generalize sigN (NC.of f) be m = sig
  generalize qexpN (NC.of f) be = q
  by_cases hq : 0 ≤ q
  · have : (-q).toNat = 0 := by lia
    simp [hq, this]
  · have : q.toNat = 0 := by lia
    simp [hq, this]

theorem isIntI_fin (s : Bool) (be m : Nat) :
    Ref.isIntI f (Value.finite s be m) =
      (let sig := sigN (NC.of f) be m
       let q := qexpN (NC.of f) be
       if 0 ≤ q then true else sig % 2 ^ (-q).toNat == 0) := by
  unfold Ref.isIntI
  rw [← sigN_eq s be m, ← qexpN_eq s be m, IEEEFloat.Fast.scale_eq]
  generalize sigN (NC.of f) be m = sig
  generalize qexpN (NC.of f) be = q
  by_cases hq : 0 ≤ q
  · have : (-q).toNat = 0 := by lia
    simp [hq, this, Nat.mod_one]
  · have : q.toNat = 0 := by lia
    simp [hq, this]

/-- `truncCore` of a finite operand: the reference truncation and
exactness, unless the magnitude is `2^(w+1)` or more. -/
theorem truncCore_fin (w : Nat) (a : Bits f) (ha : a.bexp ≠ f.maxBExp) :
    truncCore f w a =
      if sigN (NC.of f) a.bexp a.frac ≠ 0 ∧ (w : Int) < qexpN (NC.of f) a.bexp then none
      else some (Ref.roundIntI f .towardZero (decode a), Ref.isIntI f (decode a)) := by
  unfold truncCore truncFields
  simp only [bexpN_eq, fracN_eq, signN_eq, maxBE_eq, ite_eq_right ha, decode_fin ha, roundIntI_fin, isIntI_fin]
  generalize sigN (NC.of f) a.bexp a.frac = sig
  generalize qexpN (NC.of f) a.bexp = q
  by_cases hq : 0 ≤ q
  · simp only [hq, ite_true, Nat.shiftLeft_eq]
  · have hq' : ¬ (sig ≠ 0 ∧ (w : Int) < q) := by lia
    simp only [hq, ite_false, hq', Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    congr 2
    have e := Nat.div_add_mod sig (2 ^ (-q).toNat)
    have hr := Nat.mod_lt sig (Nat.two_pow_pos (-q).toNat)
    by_cases h0 : sig / 2 ^ (-q).toNat = 0
    · simp only [h0, ite_true]
      have : sig % 2 ^ (-q).toNat = sig := by lia
      rw [this]
    · simp only [h0, ite_false]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
      constructor <;> intro h <;> lia

/-- A truncation of magnitude `2^(w+1)` or more is outside `[lo, hi]`. -/
theorem trunc_big (w : Nat) (a : Bits f) (ha : a.bexp ≠ f.maxBExp) (lo hi : Int)
    (hlo : -(2 ^ w : Int) ≤ lo) (hhi : hi < 2 ^ w)
    (hb : sigN (NC.of f) a.bexp a.frac ≠ 0 ∧ (w : Int) < qexpN (NC.of f) a.bexp) :
    ¬ (lo ≤ Ref.roundIntI f .towardZero (decode a) ∧ Ref.roundIntI f .towardZero (decode a) ≤ hi) := by
  rw [decode_fin ha, roundIntI_fin]
  simp only
  generalize sigN (NC.of f) a.bexp a.frac = sig at hb
  generalize qexpN (NC.of f) a.bexp = q at hb
  have hq : 0 ≤ q := by lia
  simp only [hq, ite_true]
  have h1 : 2 ^ (w + 1) ≤ sig * 2 ^ q.toNat := by
    have : 2 ^ (w + 1) ≤ 2 ^ q.toNat := Nat.pow_le_pow_right (by decide) (by lia)
    have : 2 ^ q.toNat ≤ sig * 2 ^ q.toNat := Nat.le_mul_of_pos_left _ (by lia)
    lia
  have h2 : ((2 ^ (w + 1) : Nat) : Int) ≤ ((sig * 2 ^ q.toNat : Nat) : Int) := by exact_mod_cast h1
  have h3 : ((2 ^ (w + 1) : Nat) : Int) = 2 * (2 : Int) ^ w := by simp [Int.pow_succ]; lia
  rw [h3] at h2
  have h6 : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  generalize sig * 2 ^ q.toNat = n at h2
  intro ⟨h4, h5⟩
  split at h4 <;> split at h5 <;> lia

/-- The bounds of a `w`-bit integer type. -/
@[inline] def loI (signed : Bool) (w : Nat) : Int := bif signed then -(2 ^ (w - 1) : Int) else 0
@[inline] def hiI (signed : Bool) (w : Nat) : Int := bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1

/-- `saturateSign` from the sign bit. -/
@[inline] def satG (signed : Bool) (w : Nat) (s : Bool) : BitVec w × Flags :=
  let r : BitVec w :=
    if s then (bif signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
    else (bif signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w)
  (r, { invalid := true })

theorem satG_eq (signed : Bool) (w : Nat) (a : Bits f) :
    satG signed w a.sign = f128Policy.intInvalid signed w a := rfl

theorem two_pow_mono (w : Nat) : (2 : Int) ^ (w - 1) ≤ 2 ^ w := by
  have : ((2 ^ (w - 1) : Nat) : Int) ≤ ((2 ^ w : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by lia)
  simpa using this

theorem loI_ge (signed : Bool) (w : Nat) : -(2 ^ w : Int) ≤ loI signed w := by
  have h1 := two_pow_mono w
  have h2 : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  unfold loI; cases signed <;> simp <;> lia

theorem hiI_lt (signed : Bool) (w : Nat) : hiI signed w < 2 ^ w := by
  have h1 := two_pow_mono w
  have h2 : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  unfold hiI; cases signed <;> simp <;> lia

/-- C's truncating conversion to a `w`-bit integer under `f128Policy`. -/
@[inline] def truncG (f : Format) (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  match truncCore f w a with
  | none => satG signed w (signN (NC.of f) a.toNat)
  | some (t, ex) =>
    if loI signed w ≤ t ∧ t ≤ hiI signed w then (BitVec.ofInt w t, { precision := !ex })
    else satG signed w (signN (NC.of f) a.toNat)

/-- `truncG` from the sign and the result of `truncCore`. -/
@[inline] def truncOut (signed : Bool) (w : Nat) (s : Bool) (r : Option (Int × Bool)) : BitVec w × Flags :=
  match r with
  | none => satG signed w s
  | some (t, ex) =>
    if loI signed w ≤ t ∧ t ≤ hiI signed w then (BitVec.ofInt w t, { precision := !ex })
    else satG signed w s

theorem truncG_out (signed : Bool) (w : Nat) (a : Bits f) :
    truncG f signed w a = truncOut signed w (signN (NC.of f) a.toNat) (truncCore f w a) :=
  rfl

theorem truncG_eq (signed : Bool) (w : Nat) (a : Bits f) :
    truncG f signed w a = Ref.toInt f128Policy f .towardZero signed w a := by
  unfold truncG Ref.toInt Ref.toIntRoundI?
  simp only [unpack1_f128, signN_eq, satG_eq]
  have hlo := loI_ge signed w
  have hhi := hiI_lt signed w
  change _ = match (match decode a with
    | .finite .. => if loI signed w ≤ Ref.roundIntI f .towardZero (decode a) ∧
        Ref.roundIntI f .towardZero (decode a) ≤ hiI signed w then some (Ref.roundIntI f .towardZero (decode a))
        else none
    | _ => none) with
    | none => f128Policy.intInvalid signed w a
    | some t => (BitVec.ofInt w t, { precision := !Ref.isIntI f (decode a) })
  by_cases ha : a.bexp = f.maxBExp
  · have : truncCore f w a = none := by
      unfold truncCore truncFields; simp only [bexpN_eq, maxBE_eq, ite_eq_left ha]
    rw [this, decode_fields, ite_eq_left ha]
    by_cases hm : a.frac = 0 <;> simp [hm]
  · rw [truncCore_fin w a ha]
    by_cases hb : sigN (NC.of f) a.bexp a.frac ≠ 0 ∧ (w : Int) < qexpN (NC.of f) a.bexp
    · rw [ite_eq_left hb]
      have := trunc_big w a ha _ _ hlo hhi hb
      have hd := decode_fin ha
      simp only
      rw [hd]; simp only
      rw [← hd, ite_eq_right this]
    · rw [ite_eq_right hb]
      have hd := decode_fin ha
      simp only
      rw [hd]; simp only
      rw [← hd]
      split <;> rfl

/-- C11's conversion to an integer in `[lo, hi]` (specification form):
`none` for a NaN, an infinity, or a truncation outside the range. -/
@[inline] def toIntQ (f : Format) (w : Nat) (lo hi : Int) (a : Bits f) : Option Int :=
  match truncCore f w a with
  | none => none
  | some (t, _) => if lo ≤ t ∧ t ≤ hi then some t else none

/-- `toIntQ` from the result of `truncCore`. -/
@[inline] def toIntOut (lo hi : Int) (r : Option (Int × Bool)) : Option Int :=
  match r with
  | none => none
  | some (t, _) => if lo ≤ t ∧ t ≤ hi then some t else none

theorem toIntQ_out (w : Nat) (lo hi : Int) (a : Bits f) : toIntQ f w lo hi a = toIntOut lo hi (truncCore f w a) :=
  rfl

theorem toIntQ_eq (w : Nat) (lo hi : Int) (hlo : -(2 ^ w : Int) ≤ lo) (hhi : hi < 2 ^ w) (a : Bits f) :
    toIntQ f w lo hi a = Ref.toIntRoundI? f .towardZero lo hi a := by
  unfold toIntQ Ref.toIntRoundI?
  by_cases ha : a.bexp = f.maxBExp
  · have : truncCore f w a = none := by
      unfold truncCore truncFields; simp only [bexpN_eq, maxBE_eq, ite_eq_left ha]
    rw [this, decode_fields, ite_eq_left ha]
    by_cases hm : a.frac = 0 <;> simp [hm]
  · rw [truncCore_fin w a ha]
    have hd := decode_fin ha
    by_cases hb : sigN (NC.of f) a.bexp a.frac ≠ 0 ∧ (w : Int) < qexpN (NC.of f) a.bexp
    · rw [ite_eq_left hb]
      have := trunc_big w a ha _ _ hlo hhi hb
      rw [hd]; simp only; rw [← hd, ite_eq_right this]
    · rw [ite_eq_right hb]
      rw [hd]

/-! ## Comparisons -/

/-- The sign-magnitude key: on non-NaN encodings the numerical order is the
order of `±(bexp · 2^fb + frac)`. -/
@[inline] def keyN (C : NC) (x : Nat) : Int :=
  let mag := x &&& (C.signBit - 1)
  if signN C x then -(mag : Int) else mag

theorem mag_eq (a : Bits f) :
    a.toNat &&& ((NC.of f).signBit - 1) = a.bexp * 2 ^ f.fracBits + a.frac := by
  rw [NC.of_signBit, Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm f.e, Nat.pow_add, Nat.mod_mul]
  unfold Bits.bexp Bits.frac
  rw [Nat.mul_comm]; lia

theorem keyN_eq (a : Bits f) :
    keyN (NC.of f) a.toNat = if a.sign then -((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int)
      else ((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int) := by
  unfold keyN; rw [signN_eq, mag_eq]

/-- The four-way comparison. -/
@[inline] def cmpG (f : Format) (a b : Bits f) : Spec.Cmp :=
  let C := NC.of f
  if isNaNF C (bexpN C a.toNat) (fracN C a.toNat) || isNaNF C (bexpN C b.toNat) (fracN C b.toNat) then
    .unordered
  else
    let ka := keyN C a.toNat
    let kb := keyN C b.toNat
    if ka < kb then .lt else if kb < ka then .gt else .eq

theorem cmpG_eq (hf : f.WF) (a b : Bits f) : cmpG f a b = Ref.cmp f a b := by
  unfold cmpG Ref.cmp
  simp only [bexpN_eq, fracN_eq, isNaNF_eq, keyN_eq]
  simp only [Bits.isNaN]
  by_cases hn : ((decode a).isNaN || (decode b).isNaN) = true
  · simp only [hn, ite_true]
  simp only [hn, Bool.false_eq_true, ite_false]
  have hfa := Bits.frac_lt a
  have hfb := Bits.frac_lt b
  have cls : ∀ c : Bits f, (decode c).isNaN = false →
      (c.bexp = f.maxBExp ∧ c.frac = 0 ∧ decode c = .inf c.sign) ∨
      (c.bexp ≠ f.maxBExp ∧ decode c = .finite c.sign c.bexp c.frac) := by
    intro c hc
    by_cases h : c.bexp = f.maxBExp
    · left
      have : c.frac = 0 := frac_zero_of_max hc h
      exact ⟨h, this, decode_inf' hc h⟩
    · right; exact ⟨h, decode_fin h⟩
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
  rcases cls a hn.1 with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha3⟩ <;>
    rcases cls b hn.2 with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb3⟩
  · rw [ha3, hb3, ha1, ha2, hb1, hb2]
    have : 0 < f.maxBExp * 2 ^ f.fracBits := by
      have := hf.1
      have : 2 ^ 1 ≤ 2 ^ f.e := Nat.pow_le_pow_right (by decide) (by lia)
      unfold Format.maxBExp; exact Nat.mul_pos (by lia) (Nat.two_pow_pos _)
    simp only [Value.isInf, Nat.add_zero]
    generalize f.maxBExp * 2 ^ f.fracBits = I at *
    have h1 : ¬ (I : Int) < -I := by lia
    have h2 : -(I : Int) < I := by lia
    cases a.sign <;> cases b.sign <;> simp [h1, h2]
  · rw [ha3, hb3, ha1, ha2]
    have := IEEEFloat.Fast.mag_lt_inf b hb1
    simp only [Value.isInf, Nat.add_zero]
    generalize f.maxBExp * 2 ^ f.fracBits = I at *
    generalize b.bexp * 2 ^ f.fracBits + b.frac = M at *
    have h1 : -(I : Int) < M := by lia
    have h2 : -(I : Int) < -M := by lia
    have h3 : (M : Int) < I := by lia
    have h4 : -(M : Int) < I := by lia
    have h5 : ¬ (I : Int) < M := by lia
    have h6 : ¬ (I : Int) < -M := by lia
    cases a.sign <;> cases b.sign <;> simp [h1, h2, h3, h4, h5, h6]
  · rw [ha3, hb3, hb1, hb2]
    have := IEEEFloat.Fast.mag_lt_inf a ha1
    simp only [Value.isInf, Nat.add_zero]
    generalize f.maxBExp * 2 ^ f.fracBits = I at *
    generalize a.bexp * 2 ^ f.fracBits + a.frac = M at *
    have h1 : -(I : Int) < M := by lia
    have h2 : -(I : Int) < -M := by lia
    have h3 : (M : Int) < I := by lia
    have h4 : -(M : Int) < I := by lia
    have h7 : ¬ (M : Int) < -I := by lia
    have h8 : ¬ -(M : Int) < -I := by lia
    cases a.sign <;> cases b.sign <;> simp [h1, h2, h3, h4, h7, h8]
  · rw [ha3, hb3]
    simp only [Value.isInf, Int.lt_irrefl, ite_false, Bool.false_eq_true]
    have hm : 1 ≤ min (max a.bexp 1) (max b.bexp 1) := by lia
    have e1 := IEEEFloat.Fast.sint_scale (f := f) a.sign a.bexp a.frac (max b.bexp 1)
      (Value.finite b.sign b.bexp b.frac : Value f).qexp rfl hm
    have e2 := IEEEFloat.Fast.sint_scale (f := f) b.sign b.bexp b.frac (max a.bexp 1)
      (Value.finite a.sign a.bexp a.frac : Value f).qexp rfl (by rw [Nat.min_comm]; exact hm)
    rw [Int.min_comm, Nat.min_comm] at e2
    have hP : (0 : Int) < 2 ^ (min (max a.bexp 1) (max b.bexp 1) - 1) := Int.pow_pos (by decide)
    have L := fun x y : Int => (Int.mul_lt_mul_right (b := x) (c := y) hP)
    have inj : ∀ c d : Bits f, c.bexp * 2 ^ f.fracBits + c.frac = d.bexp * 2 ^ f.fracBits + d.frac →
        c.bexp = d.bexp ∧ c.frac = d.frac := by
      intro c d h
      have hc := Bits.frac_lt c
      have hd := Bits.frac_lt d
      have h1 : c.bexp = d.bexp := by
        have := congrArg (· / 2 ^ f.fracBits) h
        rwa [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hc,
          Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hd,
          Nat.add_zero, Nat.add_zero] at this
      exact ⟨h1, by rw [h1] at h; lia⟩
    have sc := IEEEFloat.Fast.signed_cmp a.sign b.sign (a.bexp * 2 ^ f.fracBits + a.frac)
      (b.bexp * 2 ^ f.fracBits + b.frac) (IEEEFloat.Fast.scaledSig f.fracBits a.bexp a.frac)
      (IEEEFloat.Fast.scaledSig f.fracBits b.bexp b.frac)
      (IEEEFloat.Fast.scaledSig_mono _ _ _ _ _ hfa hfb) (IEEEFloat.Fast.scaledSig_mono _ _ _ _ _ hfb hfa)
      (fun h => by obtain ⟨h1, h2⟩ := inj a b h; rw [h1, h2])
      (IEEEFloat.Fast.scaledSig_zero _ _ _) (IEEEFloat.Fast.scaledSig_zero _ _ _)
    have sc' := IEEEFloat.Fast.signed_cmp b.sign a.sign (b.bexp * 2 ^ f.fracBits + b.frac)
      (a.bexp * 2 ^ f.fracBits + a.frac) (IEEEFloat.Fast.scaledSig f.fracBits b.bexp b.frac)
      (IEEEFloat.Fast.scaledSig f.fracBits a.bexp a.frac)
      (IEEEFloat.Fast.scaledSig_mono _ _ _ _ _ hfb hfa) (IEEEFloat.Fast.scaledSig_mono _ _ _ _ _ hfa hfb)
      (fun h => by obtain ⟨h1, h2⟩ := inj b a h; rw [h1, h2])
      (IEEEFloat.Fast.scaledSig_zero _ _ _) (IEEEFloat.Fast.scaledSig_zero _ _ _)
    have hlt : Ref.sint f (Value.finite a.sign a.bexp a.frac : Value f) *
          2 ^ ((Value.finite a.sign a.bexp a.frac : Value f).qexp -
            min (Value.finite a.sign a.bexp a.frac : Value f).qexp
              (Value.finite b.sign b.bexp b.frac : Value f).qexp).toNat <
        Ref.sint f (Value.finite b.sign b.bexp b.frac : Value f) *
          2 ^ ((Value.finite b.sign b.bexp b.frac : Value f).qexp -
            min (Value.finite a.sign a.bexp a.frac : Value f).qexp
              (Value.finite b.sign b.bexp b.frac : Value f).qexp).toNat ↔
        (if a.sign then -((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int) else ((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int)) < (if b.sign then -((b.bexp * 2 ^ f.fracBits + b.frac : Nat) : Int) else ((b.bexp * 2 ^ f.fracBits + b.frac : Nat) : Int)) := by
      rw [← L, e1, e2]; exact sc
    have hgt : Ref.sint f (Value.finite b.sign b.bexp b.frac : Value f) *
          2 ^ ((Value.finite b.sign b.bexp b.frac : Value f).qexp -
            min (Value.finite a.sign a.bexp a.frac : Value f).qexp
              (Value.finite b.sign b.bexp b.frac : Value f).qexp).toNat <
        Ref.sint f (Value.finite a.sign a.bexp a.frac : Value f) *
          2 ^ ((Value.finite a.sign a.bexp a.frac : Value f).qexp -
            min (Value.finite a.sign a.bexp a.frac : Value f).qexp
              (Value.finite b.sign b.bexp b.frac : Value f).qexp).toNat ↔
        (if b.sign then -((b.bexp * 2 ^ f.fracBits + b.frac : Nat) : Int) else ((b.bexp * 2 ^ f.fracBits + b.frac : Nat) : Int)) < (if a.sign then -((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int) else ((a.bexp * 2 ^ f.fracBits + a.frac : Nat) : Int)) := by
      rw [← L, e1, e2]; exact sc'
    simp only [hlt, hgt]

/-- The flags of a comparison: invalid for a signalling NaN, or for any NaN
if `signaling`. -/
@[inline] def cmpFlagsG (f : Format) (signaling : Bool) (a b : Bits f) : Flags :=
  let C := NC.of f
  let ea := bexpN C a.toNat
  let ma := fracN C a.toNat
  let eb := bexpN C b.toNat
  let mb := fracN C b.toNat
  { invalid := bif signaling then isNaNF C ea ma || isNaNF C eb mb else isSNaNF C ea ma || isSNaNF C eb mb }

theorem cmpFlagsG_eq (signaling : Bool) (a b : Bits f) :
    cmpFlagsG f signaling a b = Spec.cmpFlags f128Policy f signaling a b := by
  unfold cmpFlagsG Spec.cmpFlags
  simp only [bexpN_eq, fracN_eq, isNaNF_eq, isSNaNF_eq]
  rfl

theorem compareG_eq (hf : f.WF) (signaling : Bool) (a b : Bits f) :
    (cmpG f a b, cmpFlagsG f signaling a b) = Spec.compare f128Policy f signaling a b := by
  unfold Spec.compare
  rw [unpack2_f128, cmpG_eq hf, Ref.cmp_eq_spec, cmpFlagsG_eq]

/-- IEEE `compareQuietEqual`. -/
@[inline] def eqG (f : Format) (a b : Bits f) : Bool × Flags :=
  let C := NC.of f
  (!(isNaNF C (bexpN C a.toNat) (fracN C a.toNat) || isNaNF C (bexpN C b.toNat) (fracN C b.toNat)) &&
    keyN C a.toNat == keyN C b.toNat, cmpFlagsG f false a b)

/-- IEEE `compareSignalingLess`. -/
@[inline] def ltG (f : Format) (a b : Bits f) : Bool × Flags :=
  let C := NC.of f
  (!(isNaNF C (bexpN C a.toNat) (fracN C a.toNat) || isNaNF C (bexpN C b.toNat) (fracN C b.toNat)) &&
    decide (keyN C a.toNat < keyN C b.toNat), cmpFlagsG f true a b)

/-- IEEE `compareSignalingLessEqual`. -/
@[inline] def leG (f : Format) (a b : Bits f) : Bool × Flags :=
  let C := NC.of f
  (!(isNaNF C (bexpN C a.toNat) (fracN C a.toNat) || isNaNF C (bexpN C b.toNat) (fracN C b.toNat)) &&
    decide (keyN C a.toNat ≤ keyN C b.toNat), cmpFlagsG f true a b)

/-- IEEE `compareQuietUnordered`. -/
@[inline] def unorderedG (f : Format) (a b : Bits f) : Bool × Flags :=
  let C := NC.of f
  (isNaNF C (bexpN C a.toNat) (fracN C a.toNat) || isNaNF C (bexpN C b.toNat) (fracN C b.toNat),
    cmpFlagsG f false a b)

theorem eqG_eq (hf : f.WF) (a b : Bits f) : eqG f a b = Spec.eq f128Policy f a b := by
  unfold Spec.eq; rw [← compareG_eq hf]
  unfold eqG cmpG
  simp only
  split <;> rename_i h
  · simp [h]
  · simp only [h]
    split <;> rename_i h1
    · simp; lia
    · split <;> rename_i h2
      · simp; lia
      · simp; lia

theorem ltG_eq (hf : f.WF) (a b : Bits f) : ltG f a b = Spec.lt f128Policy f a b := by
  unfold Spec.lt; rw [← compareG_eq hf]
  unfold ltG cmpG
  simp only
  split <;> rename_i h
  · simp [h]
  · simp only [h]
    split <;> rename_i h1
    · simp [h1]
    · split <;> rename_i h2 <;> simp [h1]

theorem leG_eq (hf : f.WF) (a b : Bits f) : leG f a b = Spec.le f128Policy f a b := by
  unfold Spec.le; rw [← compareG_eq hf]
  unfold leG cmpG
  simp only
  split <;> rename_i h
  · simp [h]
  · simp only [h]
    split <;> rename_i h1
    · simp; lia
    · split <;> rename_i h2
      · simp; lia
      · simp; lia

theorem unorderedG_eq (hf : f.WF) (a b : Bits f) : unorderedG f a b = Spec.unordered f128Policy f a b := by
  unfold Spec.unordered; rw [← compareG_eq hf]
  unfold unorderedG cmpG
  simp only
  split <;> rename_i h
  · simp [h]
  · simp only [h]
    split
    · rfl
    · split <;> rfl

/-! ## Sign operations and classification -/

@[inline] def negG (f : Format) (a : Bits f) : Bits f := a ^^^ BitVec.ofNat f.width (NC.of f).signBit
@[inline] def absG (f : Format) (a : Bits f) : Bits f := a &&& ~~~(BitVec.ofNat f.width (NC.of f).signBit)

theorem negG_eq (a : Bits f) : negG f a = Spec.neg f a := rfl
theorem absG_eq (a : Bits f) : absG f a = Spec.abs f a := rfl

@[inline] def isNaNG (f : Format) (a : Bits f) : Bool :=
  isNaNF (NC.of f) (bexpN (NC.of f) a.toNat) (fracN (NC.of f) a.toNat)
@[inline] def isSNaNG (f : Format) (a : Bits f) : Bool :=
  isSNaNF (NC.of f) (bexpN (NC.of f) a.toNat) (fracN (NC.of f) a.toNat)
@[inline] def isInfG (f : Format) (a : Bits f) : Bool :=
  bexpN (NC.of f) a.toNat == (NC.of f).maxBE && fracN (NC.of f) a.toNat == 0
@[inline] def isFiniteG (f : Format) (a : Bits f) : Bool := bexpN (NC.of f) a.toNat != (NC.of f).maxBE
@[inline] def isZeroG (f : Format) (a : Bits f) : Bool :=
  bexpN (NC.of f) a.toNat == 0 && fracN (NC.of f) a.toNat == 0
@[inline] def isSubnormalG (f : Format) (a : Bits f) : Bool :=
  bexpN (NC.of f) a.toNat == 0 && fracN (NC.of f) a.toNat != 0
@[inline] def signbitG (f : Format) (a : Bits f) : Bool := signN (NC.of f) a.toNat

theorem isNaNG_eq (a : Bits f) : isNaNG f a = a.isNaN := by
  unfold isNaNG; rw [bexpN_eq, fracN_eq, isNaNF_eq]
theorem isSNaNG_eq (a : Bits f) : isSNaNG f a = a.isSNaN := by
  unfold isSNaNG; rw [bexpN_eq, fracN_eq, isSNaNF_eq]
theorem isInfG_eq (a : Bits f) : isInfG f a = a.isInf := by
  unfold isInfG Bits.isInf; rw [bexpN_eq, fracN_eq, isInf_dec]; rfl
theorem isFiniteG_eq (a : Bits f) : isFiniteG f a = a.isFinite := by
  unfold isFiniteG Bits.isFinite; rw [bexpN_eq, decode_fields, maxBE_eq]
  by_cases h1 : a.bexp = f.maxBExp
  · simp only [h1, ite_true]; split <;> simp [Value.isFinite]
  · simp [h1, Value.isFinite]
theorem isZeroG_eq (hf : f.WF) (a : Bits f) : isZeroG f a = a.isZero := by
  unfold isZeroG Bits.isZero; rw [bexpN_eq, fracN_eq, isZero_dec hf]
theorem isSubnormalG_eq (hf : f.WF) (a : Bits f) : isSubnormalG f a = a.isSubnormal := by
  have h0 : (0 : Nat) ≠ f.maxBExp := Bits.zero_ne_maxBExp (by have := hf.1; lia)
  unfold isSubnormalG Bits.isSubnormal; rw [bexpN_eq, fracN_eq, decode_fields]
  by_cases h1 : a.bexp = f.maxBExp
  · have : a.bexp ≠ 0 := by lia
    simp only [h1, ite_true]
    split <;> simp [Value.isSubnormal, Value.cls, Bool.beq_eq_decide_eq] <;> (try split) <;> simp_all
  · simp only [h1, ite_false, Value.isSubnormal, Value.cls]
    by_cases h2 : a.bexp = 0 <;> by_cases h3 : a.frac = 0 <;> simp [h2, h3, Bool.beq_eq_decide_eq]
theorem signbitG_eq (a : Bits f) : signbitG f a = a.sign := signN_eq a

/-! ## Equal to the specification -/

theorem add_spec (hf : f.WF) (rm : RoundingMode) (a b : Bits f) :
    addG f rm false a b = Spec.add f128Policy f rm a b := by
  rw [addG_eq hf, ite_eq_right (by decide)]; exact Ref.add_eq_spec _ _ _ _ _
theorem sub_spec (hf : f.WF) (rm : RoundingMode) (a b : Bits f) :
    addG f rm true a b = Spec.sub f128Policy f rm a b := by
  rw [addG_eq hf, ite_eq_left rfl]; exact Ref.sub_eq_spec _ _ _ _ _
theorem mul_spec (hf : f.WF) (rm : RoundingMode) (a b : Bits f) :
    mulG f rm a b = Spec.mul f128Policy f rm a b := by
  rw [mulG_eq hf]; exact Ref.mul_eq_spec _ _ _ _ _
theorem fma_spec (hf : f.WF) (rm : RoundingMode) (x y z : Bits f) :
    fmaG f rm x y z = Spec.fma f128Policy f rm x y z := by
  rw [fmaG_eq hf]; exact Ref.fma_eq_spec _ _ _ _ _ _
theorem div_spec (hf : f.WF) (rm : RoundingMode) (a b : Bits f) :
    divG f rm a b = Spec.div f128Policy f rm a b := by
  rw [divG_eq hf]
  refine Ref.div_eq_spec _ _ _ (fun a b h => ?_) _ _
  cases hb : b.isNaN
  · rfl
  · rw [nan2_f128, selectNaN2_some a b (by simp [hb])] at h; cases h
theorem sqrt_spec (hf : f.WF) (hr : (f.fracBits : Int) ≤ -f.emin) (rm : RoundingMode) (a : Bits f) :
    sqrtG f rm a = Spec.sqrt f128SqrtPolicy f rm a := by
  rw [sqrtG_eq hf hr]
  refine Ref.sqrt_eq_spec _ _ _ (fun a h => ?_) _
  cases ha : a.isNaN
  · rfl
  · have h' : selectNaN false [a] = none := h
    rw [selectNaN1_some a ha] at h'; cases h'
theorem conv_spec (src dst : Format) (rm : RoundingMode) (a : Bits src) :
    convG src dst rm a = Spec.convert f128Policy rm src dst a := by
  rw [convG_eq, Ref.convert_eq_spec]
theorem ofInt_spec (rm : RoundingMode) (n : Int) : ofIntG f rm n = Spec.ofInt f128Policy f rm n := by
  rw [ofIntG_eq, Ref.ofInt_eq_spec]
theorem trunc_spec (signed : Bool) (w : Nat) (a : Bits f) :
    truncG f signed w a = Spec.toInt f128Policy f .towardZero signed w a := by
  rw [truncG_eq]; exact Ref.toInt_eq_spec _ _ _ _ _ _
theorem toIntQ_spec (w : Nat) (lo hi : Int) (hlo : -(2 ^ w : Int) ≤ lo) (hhi : hi < 2 ^ w) (a : Bits f) :
    toIntQ f w lo hi a = Spec.toInt? f lo hi a := by
  rw [toIntQ_eq w lo hi hlo hhi, Ref.toIntRoundI?_eq]; rfl

end Fast
end F128
end AArch64Float
