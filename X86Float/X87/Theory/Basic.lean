/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Spec.Basic
public import X86Float.X87.Ref.Basic
public import IEEEFloat.Ref.BasicCorrect
public import IEEEFloat.Theory.Explicit
public import IEEEFloat.Theory.DoubleRounding
public import IEEEFloat.Theory.ToInt
public import X86Float.Theory.Representable
public import X86Float.Theory.ClassTables
public import X86Float.Theory.QuietNaN
public import X86Float.Theory.ToIntBasic

open IEEEFloat

@[expose] public section

/-!
# x87 extended: theory of the encodings and conversions

The theorems of PLAN.md's *Theory*, group *x87 and binary128*, for the
operations of `X86Float.X87.Spec.Basic`.  The encoding facts that hold for every
explicit-bit format are in `IEEEFloat.Theory.Explicit`; this module has the
x87 instances and the conversions.

* **Policies.** On conversions `x87Policy` is the SSE policy
  (`convert_x87Policy`), and the store policy differs from it only in the
  denormal-operand flag (`convert_store`).
* **Canonical results** of `fld32`, `fld64`, `fild`, `ofInt` and the
  integer conversions; `fchs` and `fabs` change only the sign and keep the
  class.
* **Exact widening** (`fldFrom_exact`, `fld32_exact`, `fld64_exact`) and the
  round trips through a store (`fst32_fld32`, `fst64_fld64`, and their NaN
  forms).
* **Integers** of magnitude up to `2^64` are exact (`ofInt_exact`,
  `fild_exact`, `ofInt64_exact`, `ofUInt64_exact`).
* **Double rounding**: the x87 format is a valid round-to-odd intermediate
  for binary64 and binary32; rounding to nearest twice is not rounding once
  (`double_rounding_nearest_ne`).
* **Integer conversions** agree with the specification forms (`fist_of_toIntRound?`,
  `fisttp_of_toInt?`), and the minimum integer is not invalid.
* **`C1`** of each instruction.
* **Class tables** of the conversions over the operand classes.
-/

namespace X86Float
namespace X87

open _root_.X86Float.X87.Ref _root_.IEEEFloat.Ref

/-! ## The policies on conversions -/

/-- On conversions, `x87Policy` is the SSE policy. -/
theorem convert_x87Policy (rm : RoundingMode) (src dst : Format) (a : Bits src) :
    IEEEFloat.Spec.convert x87Policy rm src dst a = IEEEFloat.Spec.convert x86Policy rm src dst a := rfl

/-- The class table of a conversion under the store policy: the SSE
conversion without the denormal-operand flag. -/
theorem convert_store (rm : RoundingMode) (src dst : Format) (a : Bits src) :
    IEEEFloat.Spec.convert x87StorePolicy rm src dst a =
      if a.isNaN then NaN.convert src dst a
      else if a.isInf then (IEEEFloat.Spec.inf dst a.sign, {})
      else IEEEFloat.Spec.finite dst rm (decode a).rat a.sign := by
  unfold IEEEFloat.Spec.convert Bits.isNaN Bits.isInf
  simp only [x87StorePolicy, x87Policy, x86Policy, Policy.unpack1]
  rw [← decode_sign a]
  cases decode a <;>
    simp [Value.isNaN, Value.isInf, Policy.finite, Policy.roundBits, Policy.round,
      IEEEFloat.Spec.finite, IEEEFloat.roundBits_def, Policy.denormalValue, IEEEFloat.Spec.inf,
      roundWith_afterRounding, Flags.or_empty, Value.sign]

/-- The result bits of a store are those of the SSE conversion. -/
theorem convert_store_fst (rm : RoundingMode) (src dst : Format) (a : Bits src) :
    (IEEEFloat.Spec.convert x87StorePolicy rm src dst a).1 =
      (IEEEFloat.Spec.convert x86Policy rm src dst a).1 := by
  rw [convert_store, SSE.convert_table]
  split
  · rfl
  · split
    · rfl
    · rfl

theorem ofInt_x87Policy (rm : RoundingMode) (n : Int) :
    IEEEFloat.Spec.ofInt x87Policy fmt rm n = IEEEFloat.Spec.finite fmt rm n false := rfl

/-! ## Unfolding the operations on an operand

`fstTo`, `fist`, `toInt?` and `toIntRound?` match on `x.operand`.  The kernel
cannot unfold that match for a variable `x` at the concrete format (reducing
the discriminant unrolls arithmetic on 80-bit numerals), so each is restated
as a function of the operand, by definition and with the same matcher; the
theorems below rewrite the operand first and then reduce. -/

/-- `fstTo` as a function of the operand. -/
def fstOp (dst : Format) (rm : RoundingMode) (o : Option (Bits fmt × Bool)) : Bits dst × Status :=
  fstTo.match_1 (fun _ => Bits dst × Status) o
    (fun _ => (NaN.default dst, { flags := { invalid := true } }))
    (fun b _ =>
      have r := IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b
      (r.1, { flags := r.2, c1 := roundedUp (decode b).rat (decode r.1) r.2 }))

theorem fstTo_eq_fstOp (dst : Format) (rm : RoundingMode) (x : F80) :
    fstTo dst rm x = fstOp dst rm x.operand := rfl

/-- `fist` as a function of the operand. -/
def fistOp (rm : RoundingMode) (w : Nat) (o : Option (Bits fmt × Bool)) : BitVec w × Status :=
  fstTo.match_1 (fun _ => BitVec w × Status) o
    (fun _ => (X86Float.intIndefinite w, { flags := { invalid := true } }))
    (fun b _ =>
      have r := IEEEFloat.Spec.toInt x87Policy fmt rm true w b
      (r.1, { flags := r.2, c1 := roundedUpInt (decode b).rat r.1.toInt r.2 }))

theorem fist_eq_fistOp (rm : RoundingMode) (w : Nat) (x : F80) :
    fist rm w x = fistOp rm w x.operand := rfl

/-- `toIntRound?` as a function of the operand. -/
def toIntRoundOp (rm : RoundingMode) (lo hi : Int) (o : Option (Bits fmt × Bool)) : Option Int :=
  fstTo.match_1 (fun _ => Option Int) o (fun _ => none)
    (fun b _ => IEEEFloat.Spec.toIntRound? fmt rm lo hi b)

theorem toIntRound?_eq_toIntRoundOp (rm : RoundingMode) (lo hi : Int) (x : F80) :
    toIntRound? rm lo hi x = toIntRoundOp rm lo hi x.operand := rfl

/-- `toInt?` as a function of the operand. -/
def toIntOp (lo hi : Int) (o : Option (Bits fmt × Bool)) : Option Int :=
  fstTo.match_1 (fun _ => Option Int) o (fun _ => none)
    (fun b _ => IEEEFloat.Spec.toInt? fmt lo hi b)

theorem toInt?_eq_toIntOp (lo hi : Int) (x : F80) : toInt? lo hi x = toIntOp lo hi x.operand := rfl

/-- `toInt?` is `toIntRound?` toward zero. -/
theorem toInt?_eq_toIntRound? (lo hi : Int) (x : F80) :
    toInt? lo hi x = toIntRound? .towardZero lo hi x := by
  rw [toInt?_eq_toIntOp, toIntRound?_eq_toIntRoundOp]
  cases x.operand with
  | none => rfl
  | some p => obtain ⟨b, d⟩ := p; rfl

theorem fstTo_of_operand {dst : Format} {rm : RoundingMode} {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) :
    fstTo dst rm x =
      ((IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).1,
        { flags := (IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).2,
          c1 := roundedUp (decode b).rat (decode (IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).1)
            (IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).2 }) := by
  rw [fstTo_eq_fstOp, h]; rfl

theorem fstTo_of_operand_none {dst : Format} {rm : RoundingMode} {x : F80} (h : x.operand = none) :
    fstTo dst rm x = (NaN.default dst, { flags := { invalid := true } }) := by
  rw [fstTo_eq_fstOp, h]; rfl

theorem fist_of_operand {rm : RoundingMode} {w : Nat} {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) :
    fist rm w x =
      ((IEEEFloat.Spec.toInt x87Policy fmt rm true w b).1,
        { flags := (IEEEFloat.Spec.toInt x87Policy fmt rm true w b).2,
          c1 := roundedUpInt (decode b).rat (IEEEFloat.Spec.toInt x87Policy fmt rm true w b).1.toInt
            (IEEEFloat.Spec.toInt x87Policy fmt rm true w b).2 }) := by
  rw [fist_eq_fistOp, h]; rfl

theorem fist_of_operand_none {rm : RoundingMode} {w : Nat} {x : F80} (h : x.operand = none) :
    fist rm w x = (X86Float.intIndefinite w, { flags := { invalid := true } }) := by
  rw [fist_eq_fistOp, h]; rfl

theorem toIntRound?_of_operand {rm : RoundingMode} {lo hi : Int} {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) : toIntRound? rm lo hi x = IEEEFloat.Spec.toIntRound? fmt rm lo hi b := by
  rw [toIntRound?_eq_toIntRoundOp, h]; rfl

theorem toIntRound?_of_operand_none {rm : RoundingMode} {lo hi : Int} {x : F80} (h : x.operand = none) :
    toIntRound? rm lo hi x = none := by
  rw [toIntRound?_eq_toIntRoundOp, h]; rfl

theorem fstTo_ofCanon (dst : Format) (rm : RoundingMode) (b : Bits fmt) :
    fstTo dst rm (ofCanon b) =
      ((IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).1,
        { flags := (IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).2,
          c1 := roundedUp (decode b).rat (decode (IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).1)
            (IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).2 }) :=
  fstTo_of_operand (XBits.operand_ofCanon b)

/-! ## Canonical results -/

theorem fld32_isCanonical (a : BitVec 32) : (fld32 a).1.isCanonical = true :=
  isCanonical_ofCanon _

theorem fld64_isCanonical (a : BitVec 64) : (fld64 a).1.isCanonical = true :=
  isCanonical_ofCanon _

theorem fldFrom_isCanonical (src : Format) (a : Bits src) : (fldFrom src a).1.isCanonical = true :=
  isCanonical_ofCanon _

theorem ofInt_isCanonical (rm : RoundingMode) (n : Int) : (ofInt rm n).1.isCanonical = true :=
  isCanonical_ofCanon _

theorem fild_isCanonical (w : Nat) (n : BitVec w) : (fild w n).1.isCanonical = true :=
  isCanonical_ofCanon _

theorem ofInt64_isCanonical (n : Int64) : (ofInt64 n).isCanonical = true :=
  isCanonical_ofCanon _

theorem ofUInt64_isCanonical (n : UInt64) : (ofUInt64 n).isCanonical = true :=
  isCanonical_ofCanon _

theorem ofInt128_isCanonical (rm : RoundingMode) (n : BitVec 128) :
    (ofInt128With rm n).1.isCanonical = true :=
  isCanonical_ofCanon _

theorem ofUInt128_isCanonical (rm : RoundingMode) (n : BitVec 128) :
    (ofUInt128With rm n).1.isCanonical = true :=
  isCanonical_ofCanon _

/-! ## `fchs` and `fabs` change only the sign bit -/

/-- `fchs` flips the sign of the `J`-dropped encoding and keeps `J`. -/
theorem fchs_fields (x : F80) :
    (fchs x).1.jbit = x.jbit ∧ (fchs x).1.dropJ = IEEEFloat.Spec.neg fmt x.dropJ :=
  ⟨XBits.jbit_neg x, XBits.dropJ_neg x⟩

/-- `fabs` clears the sign of the `J`-dropped encoding and keeps `J`. -/
theorem fabs_fields (x : F80) :
    (fabs x).1.jbit = x.jbit ∧ (fabs x).1.dropJ = IEEEFloat.Spec.abs fmt x.dropJ :=
  ⟨XBits.jbit_abs x, XBits.dropJ_abs x⟩

theorem fchs_sign (x : F80) :
    (fchs x).1.sign = !x.sign ∧ (fchs x).1.bexp = x.bexp ∧ (fchs x).1.frac = x.frac :=
  ⟨XBits.sign_neg x, XBits.bexp_neg x, XBits.frac_neg x⟩

theorem fabs_sign (x : F80) :
    (fabs x).1.sign = false ∧ (fabs x).1.bexp = x.bexp ∧ (fabs x).1.frac = x.frac :=
  ⟨XBits.sign_abs x, XBits.bexp_abs x, XBits.frac_abs x⟩

/-- `fchs` keeps the class, canonical or not (the IEEE classes carry no sign),
and canonicity. -/
theorem cls_fchs (x : F80) : cls (fchs x).1 = cls x ∧ (fchs x).1.isCanonical = x.isCanonical :=
  ⟨XBits.cls_neg x, XBits.isCanonical_neg x⟩

theorem cls_fabs (x : F80) : cls (fabs x).1 = cls x ∧ (fabs x).1.isCanonical = x.isCanonical :=
  ⟨XBits.cls_abs x, XBits.isCanonical_abs x⟩

/-- `fchs` and `fabs` raise nothing and clear `C1`. -/
theorem fchs_status (x : F80) : (fchs x).2 = {} := rfl
theorem fabs_status (x : F80) : (fabs x).2 = {} := rfl

/-- `fchs` is an involution. -/
theorem fchs_fchs (x : F80) : (fchs (fchs x).1).1 = x := by
  unfold fchs XBits.neg; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ## Exact widening and the round trip through a store -/

section Widening

variable {src : Format}

theorem fldFrom_eq (src : Format) (a : Bits src) :
    fldFrom src a = (ofCanon (IEEEFloat.Spec.convert x86Policy .nearestEven src fmt a).1,
      { flags := (IEEEFloat.Spec.convert x86Policy .nearestEven src fmt a).2 }) := rfl

/-- `fld` clears `C1`. -/
theorem fldFrom_c1 (src : Format) (a : Bits src) : (fldFrom src a).2.c1 = false := rfl

theorem toRat?_ofCanon (b : Bits fmt) : (ofCanon b).toRat? = b.toRat? := XBits.toRat?_ofCanon b

theorem sign_ofCanon (b : Bits fmt) : (ofCanon b).sign = b.sign := XBits.sign_ofCanon b

/-- **Widening is exact.**  For a source format whose precision and exponent
width are at most the x87 format's (binary16, bfloat16, binary32, binary64),
loading a non-NaN gives a canonical encoding with the same value and sign,
raising only the denormal-operand flag, exactly for a subnormal source, and
clearing `C1`. -/
theorem fldFrom_exact (hs : src.WF) (hp : src.p ≤ 64) (he : src.e ≤ 15) {a : Bits src}
    (ha : a.isNaN = false) :
    (fldFrom src a).1.isCanonical = true ∧ (fldFrom src a).1.toRat? = a.toRat? ∧
      (fldFrom src a).1.sign = a.sign ∧
      (fldFrom src a).2 = { flags := { denormal := a.isSubnormal } } := by
  refine ⟨fldFrom_isCanonical src a, ?_⟩
  rw [fldFrom_eq, toRat?_ofCanon, sign_ofCanon]
  cases hi : a.isInf
  · have hfin : (decode a).isFinite = true := Bits.isFinite_of_not ha hi
    obtain ⟨v, h1, h2, -, h4, h5⟩ :=
      X86Float.convert_finite hs Format.x87_wf hp he .nearestEven a hfin
    rw [h1]
    refine ⟨?_, ?_, rfl⟩
    · unfold Bits.toRat?; rw [decode_encode h2, h5]
    · rw [← decode_sign, decode_encode h2, h4, decode_sign]
  · rw [SSE.convert_table]
    simp only [ha, hi, Bool.false_eq_true, ite_false, ite_true]
    have hd : decode a = .inf a.sign := by
      conv => lhs; rw [IEEEFloat.Spec.eq_inf_of_isInf hi]
      exact IEEEFloat.Spec.decode_inf _
    refine ⟨?_, IEEEFloat.Spec.inf_sign _, ?_⟩
    · unfold Bits.toRat?; rw [IEEEFloat.Spec.decode_inf, hd]; rfl
    · rw [IEEEFloat.Spec.isSubnormal_of_isInf hi]

/-- **Widening a NaN** quiets it: the result is a canonical quiet NaN with the
same sign, the fraction moved to the top of the 63-bit fraction with the
quiet bit set, and invalid exactly for a signalling source. -/
theorem fldFrom_nan (hp : src.p ≤ 64) {a : Bits src} (ha : a.isNaN = true) :
    (fldFrom src a).1.isCanonical = true ∧ (fldFrom src a).1.dropJ.isQNaN = true ∧
      (fldFrom src a).1.sign = a.sign ∧
      (fldFrom src a).1.frac = (a.frac * 2 ^ (fmt.fracBits - src.fracBits) ||| Value.quietBit fmt) ∧
      (fldFrom src a).2 = { flags := { invalid := a.isSNaN } } := by
  have hfb : src.fracBits ≤ fmt.fracBits := by
    show src.p - 1 ≤ 64 - 1; lia
  refine ⟨fldFrom_isCanonical src a, ?_⟩
  rw [fldFrom_eq, SSE.convert_nan _ _ _ ha]
  obtain ⟨hq, hs, hfl⟩ := NaN.convert_isQNaN src fmt Format.x87_wf a
  refine ⟨by unfold ofCanon; rw [XBits.ofCanon_dropJ]; exact hq, by rw [sign_ofCanon, hs], ?_,
    by rw [hfl]⟩
  have hd := NaN.decode_convert src fmt Format.x87_wf a
  simp only [hfb, ite_true] at hd
  unfold ofCanon; rw [XBits.frac_ofCanon]
  generalize (NaN.convert src fmt a).1 = b at hd
  have hn : b.isNaN = true := by unfold Bits.isNaN; rw [hd]; rfl
  have := (Bits.isNaN_iff b).1 hn
  simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, this.1, ite_true,
    this.2, ite_false] at hd
  injection hd

theorem roundedUp_empty {g : Format} (q : Rat) (v : Value g) : roundedUp q v {} = false := rfl

theorem fstTo_ofCanon_of_flags {dst : Format} {rm : RoundingMode} {b : Bits fmt}
    (h : (IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).2 = {}) :
    fstTo dst rm (ofCanon b) = ((IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b).1, {}) := by
  rw [fstTo_ofCanon, h, roundedUp_empty]

/-- Storing back a widened encoding raises nothing (a widened NaN is quiet). -/
theorem store_widen_flags (hs : src.WF) (hp : src.p ≤ 64) (he : src.e ≤ 15)
    (rm : RoundingMode) (a : Bits src) :
    (IEEEFloat.Spec.convert x87StorePolicy rm fmt src
      (IEEEFloat.Spec.convert x86Policy .nearestEven src fmt a).1).2 = {} := by
  rw [convert_store]
  rcases Bits.trichotomy a with ⟨hn, -, -⟩ | ⟨hn, hi, -⟩ | ⟨hn, hi, hfin⟩
  · rw [SSE.convert_nan _ _ _ hn, ite_eq_left (NaN.convert_isNaN src fmt Format.x87_wf a)]
    show ({ invalid := (NaN.convert src fmt a).1.isSNaN } : Flags) = {}
    rw [Bits.isSNaN_of_isQNaN (NaN.convert_isQNaN src fmt Format.x87_wf a).1]
  · rw [SSE.convert_table]
    simp only [hn, hi, Bool.false_eq_true, ite_false, ite_true]
    rw [ite_eq_right (by rw [IEEEFloat.Bits.isNaN_eq_false_of_isInf (IEEEFloat.Spec.inf_isInf _)]; decide),
      ite_eq_left (IEEEFloat.Spec.inf_isInf _)]
  · obtain ⟨v, h1, h2, h3, -, h5⟩ :=
      X86Float.convert_finite hs Format.x87_wf hp he .nearestEven a hfin
    rw [h1]
    have hdv : decode (encode v : Bits fmt) = v := decode_encode h2
    have hfv : (encode v : Bits fmt).isFinite = true := by unfold Bits.isFinite; rw [hdv]; exact h3
    rw [ite_eq_right (by rw [IEEEFloat.Bits.isNaN_eq_false_of_isFinite hfv]; decide),
      ite_eq_right (by rw [IEEEFloat.Bits.isInf_eq_false_of_isFinite hfv]; decide)]
    unfold IEEEFloat.Spec.finite
    split
    · rfl
    · rename_i h0
      have hq : (decode (encode v : Bits fmt)).rat = (decode a).rat := by
        unfold Value.rat; rw [hdv, h5]
      rw [hq] at h0 ⊢
      have := roundBits_rat hs rm a hfin h0
      rw [this]

/-- **Widening then storing is the identity** on every encoding of the source
that is not a signalling NaN, in every rounding mode of the store, and the
store raises nothing (so `C1` is clear). -/
theorem fstTo_fldFrom (hs : src.WF) (hp : src.p ≤ 64) (he : src.e ≤ 15) (rm : RoundingMode)
    {a : Bits src} (ha : a.isSNaN = false) : fstTo src rm (fldFrom src a).1 = (a, {}) := by
  rw [fldFrom_eq, fstTo_ofCanon_of_flags (store_widen_flags hs hp he rm a), convert_store_fst]
  congr 1
  rcases Bits.trichotomy a with ⟨hn, -, -⟩ | ⟨hn, hi, -⟩ | ⟨hn, hi, hfin⟩
  · rw [X86Float.convert_convert_nan hs Format.x87_wf hp .nearestEven rm a hn]
    have hq : a.isQNaN = true := Bits.isQNaN_of_isSNaN hn ha
    rw [← IEEEFloat.Bits.decode_quiet hs (Bits.bexp_of_isNaN hn), encode_decode,
      Bits.quiet_of_isQNaN hs hq]
  · exact X86Float.convert_convert hs Format.x87_wf hp he .nearestEven rm a (.inr hi)
  · exact X86Float.convert_convert hs Format.x87_wf hp he .nearestEven rm a (.inl hfin)

/-- **A signalling NaN through a load and a store** comes back quieted, with
its sign and payload; the load raised invalid, the store raises nothing. -/
theorem fstTo_fldFrom_nan (hs : src.WF) (hp : src.p ≤ 64) (rm : RoundingMode) {a : Bits src}
    (ha : a.isNaN = true) : fstTo src rm (fldFrom src a).1 = (NaN.quiet a, {}) := by
  have hb := NaN.convert_isQNaN src fmt Format.x87_wf a
  have hbn := NaN.convert_isNaN src fmt Format.x87_wf a
  have hfl : (IEEEFloat.Spec.convert x87StorePolicy rm fmt src
      (IEEEFloat.Spec.convert x86Policy .nearestEven src fmt a).1).2 = {} := by
    rw [convert_store, SSE.convert_nan _ _ _ ha, ite_eq_left hbn]
    show ({ invalid := (NaN.convert src fmt a).1.isSNaN } : Flags) = {}
    rw [Bits.isSNaN_of_isQNaN hb.1]
  rw [fldFrom_eq, fstTo_ofCanon_of_flags hfl, convert_store_fst,
    X86Float.convert_convert_nan hs Format.x87_wf hp .nearestEven rm a ha,
    ← IEEEFloat.Bits.decode_quiet hs (Bits.bexp_of_isNaN ha), encode_decode]
  rfl

end Widening

/-! ### binary32 and binary64 -/

theorem fld32_exact {a : BitVec 32} (ha : Bits.isNaN (f := Format.binary32) a = false) :
    (fld32 a).1.isCanonical = true ∧ (fld32 a).1.toRat? = Bits.toRat? (f := Format.binary32) a ∧
      (fld32 a).1.sign = Bits.sign (f := Format.binary32) a ∧
      (fld32 a).2 = { flags := { denormal := Bits.isSubnormal (f := Format.binary32) a } } :=
  fldFrom_exact Format.binary32_wf (by decide) (by decide) ha

theorem fld64_exact {a : BitVec 64} (ha : Bits.isNaN (f := Format.binary64) a = false) :
    (fld64 a).1.isCanonical = true ∧ (fld64 a).1.toRat? = Bits.toRat? (f := Format.binary64) a ∧
      (fld64 a).1.sign = Bits.sign (f := Format.binary64) a ∧
      (fld64 a).2 = { flags := { denormal := Bits.isSubnormal (f := Format.binary64) a } } :=
  fldFrom_exact Format.binary64_wf (by decide) (by decide) ha

theorem fld32_c1 (a : BitVec 32) : (fld32 a).2.c1 = false := rfl

theorem fld64_c1 (a : BitVec 64) : (fld64 a).2.c1 = false := rfl

/-- `fst m32fp` after `fld m32fp` is the identity on every non-signalling
encoding, in every rounding mode, with no flags. -/
theorem fst32_fld32 (rm : RoundingMode) {a : BitVec 32}
    (ha : Bits.isSNaN (f := Format.binary32) a = false) : fst32 rm (fld32 a).1 = (a, {}) :=
  fstTo_fldFrom Format.binary32_wf (by decide) (by decide) rm ha

theorem fst64_fld64 (rm : RoundingMode) {a : BitVec 64}
    (ha : Bits.isSNaN (f := Format.binary64) a = false) : fst64 rm (fld64 a).1 = (a, {}) :=
  fstTo_fldFrom Format.binary64_wf (by decide) (by decide) rm ha

/-- A signalling binary32 NaN: `fld m32fp` raises invalid, and the round trip
gives the quieted NaN, sign and payload kept, with no flags from the store. -/
theorem fst32_fld32_snan (rm : RoundingMode) {a : BitVec 32}
    (ha : Bits.isSNaN (f := Format.binary32) a = true) :
    (fld32 a).2 = { flags := { invalid := true } } ∧
      fst32 rm (fld32 a).1 = (NaN.quiet (f := Format.binary32) a, {}) := by
  have hn := Bits.isNaN_of_isSNaN ha
  refine ⟨?_, fstTo_fldFrom_nan Format.binary32_wf (by decide) rm hn⟩
  have := (fldFrom_nan (src := Format.binary32) (by decide) hn).2.2.2.2
  rw [ha] at this; exact this

theorem fst64_fld64_snan (rm : RoundingMode) {a : BitVec 64}
    (ha : Bits.isSNaN (f := Format.binary64) a = true) :
    (fld64 a).2 = { flags := { invalid := true } } ∧
      fst64 rm (fld64 a).1 = (NaN.quiet (f := Format.binary64) a, {}) := by
  have hn := Bits.isNaN_of_isSNaN ha
  refine ⟨?_, fstTo_fldFrom_nan Format.binary64_wf (by decide) rm hn⟩
  have := (fldFrom_nan (src := Format.binary64) (by decide) hn).2.2.2.2
  rw [ha] at this; exact this

/-! ## Integers -/

theorem _root_.IEEEFloat.Bits.toRat?_of_isFinite {f : Format} {a : Bits f} (h : a.isFinite = true) :
    a.toRat? = some (decode a).rat := by
  unfold Bits.toRat? Value.rat
  unfold Bits.isFinite at h
  cases hd : decode a with
  | finite => rfl
  | inf => rw [hd] at h; cases h
  | nan => rw [hd] at h; cases h

theorem ofInt_eq (rm : RoundingMode) (n : Int) :
    ofInt rm n = (ofCanon (IEEEFloat.Spec.finite fmt rm n false).1,
      { flags := (IEEEFloat.Spec.finite fmt rm n false).2,
        c1 := roundedUp (n : Rat) (decode (IEEEFloat.Spec.finite fmt rm n false).1)
          (IEEEFloat.Spec.finite fmt rm n false).2 }) := rfl

private theorem finite_int_exact (rm : RoundingMode) {n : Int} (hn : n.natAbs ≤ 2 ^ 64) :
    (IEEEFloat.Spec.finite fmt rm (n : Rat) false).1.toRat? = some (n : Rat) ∧
      (IEEEFloat.Spec.finite fmt rm (n : Rat) false).2 = {} := by
  have hrep : Representable fmt (n : Rat) :=
    representable_int_of_natAbs_le_two_pow Format.x87_wf (by decide) hn
  unfold IEEEFloat.Spec.finite
  split
  · rename_i h0
    refine ⟨?_, rfl⟩
    unfold Bits.toRat?
    rw [decode_encode (by decide), h0]
    simp [Value.zero, Value.toRat?, Value.sig]
  · rename_i h0
    obtain ⟨be, m, h1, h2, h3, hfl⟩ := round_of_representable Format.x87_wf rm hrep h0
    rw [roundBits_def]
    generalize hR : round fmt rm (n : Rat) = R at h1 h3 hfl
    obtain ⟨R1, R2⟩ := R
    simp only at h1 h3 hfl ⊢
    refine ⟨?_, hfl⟩
    unfold Bits.toRat?; rw [h1, decode_encode h2, ← h1, h3]

/-- **Integers of magnitude at most `2^64` are exact** at the x87 format: in
every rounding mode `ofInt` gives the integer, raises nothing and clears
`C1`. -/
theorem ofInt_exact (rm : RoundingMode) {n : Int} (hn : n.natAbs ≤ 2 ^ 64) :
    (ofInt rm n).1.toRat? = some (n : Rat) ∧ (ofInt rm n).2 = {} := by
  obtain ⟨h1, h2⟩ := finite_int_exact rm hn
  rw [ofInt_eq, toRat?_ofCanon]
  refine ⟨h1, ?_⟩
  rw [h2, roundedUp_empty]

/-- `fild` from 16, 32 or 64 bits is exact, raises nothing and clears
`C1`. -/
theorem fild_exact {w : Nat} (hw : w ≤ 64) (n : BitVec w) :
    (fild w n).1.toRat? = some (n.toInt : Rat) ∧ (fild w n).2 = {} := by
  have h1 := BitVec.le_toInt n
  have h2 := BitVec.toInt_lt (x := n)
  have e : ((2 ^ (w - 1) : Nat) : Int) = 2 ^ (w - 1) := by push_cast; rfl
  rw [← e] at h1 h2
  have hp : 2 ^ (w - 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
  exact ofInt_exact .nearestEven (by lia)

/-- Every signed 64-bit integer is exact. -/
theorem ofInt64_exact (n : Int64) :
    (ofInt64 n).toRat? = some (n.toInt : Rat) ∧ (ofInt .nearestEven n.toInt).2 = {} := by
  have h1 := Int64.le_toInt n
  have h2 := Int64.toInt_lt n
  exact ofInt_exact .nearestEven (by lia)

/-- Every unsigned 64-bit integer is exact. -/
theorem ofUInt64_exact (n : UInt64) :
    (ofUInt64 n).toRat? = some (n.toNat : Rat) ∧ (ofInt .nearestEven n.toNat).2 = {} := by
  have h1 := UInt64.toNat_lt n
  have := ofInt_exact .nearestEven (n := (n.toNat : Int)) (by lia)
  rw [Rat.intCast_natCast] at this
  exact this

/-! ## Double rounding -/

/-- **The x87 format is a valid round-to-odd intermediate for binary64**:
`64 ≥ 53 + 2`, and its exponent range covers binary64's.  Rounding to odd at
the x87 format and then to binary64 in any mode is rounding to binary64
once, value and flags. -/
theorem round_round_odd_binary64 (rm : RoundingMode) (q : Rat) :
    round Format.binary64 rm (round fmt .odd q).1.rat = round Format.binary64 rm q :=
  round_round_odd Format.binary64_wf Format.x87_wf (by decide) (by decide +kernel)
    (by decide +kernel) rm q

/-- The same for binary32. -/
theorem round_round_odd_binary32 (rm : RoundingMode) (q : Rat) :
    round Format.binary32 rm (round fmt .odd q).1.rat = round Format.binary32 rm q :=
  round_round_odd Format.binary32_wf Format.x87_wf (by decide) (by decide +kernel)
    (by decide +kernel) rm q

/-- **Rounding to nearest twice is not rounding once** (a non-theorem with a
counterexample).  `q = 2^80 + 2^27 + 1` rounds at the x87 format (quantum
`2^17` there) to `2^80 + 2^27`, the midpoint of the binary64 neighbours
`2^80` and `2^80 + 2^28`; that tie goes to the even `2^80`.  Rounded directly,
`q` is above the midpoint and goes to `2^80 + 2^28`. -/
theorem double_rounding_nearest_counterexample :
    (round fmt .nearestEven ((2 ^ 80 + 2 ^ 27 + 1 : Nat) : Rat)).1.rat = 2 ^ 80 + 2 ^ 27 ∧
      (round Format.binary64 .nearestEven
        (round fmt .nearestEven ((2 ^ 80 + 2 ^ 27 + 1 : Nat) : Rat)).1.rat).1.rat = 2 ^ 80 ∧
      (round Format.binary64 .nearestEven ((2 ^ 80 + 2 ^ 27 + 1 : Nat) : Rat)).1.rat =
        2 ^ 80 + 2 ^ 28 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem double_rounding_nearest_ne :
    (round Format.binary64 .nearestEven
        (round fmt .nearestEven ((2 ^ 80 + 2 ^ 27 + 1 : Nat) : Rat)).1.rat).1 ≠
      (round Format.binary64 .nearestEven ((2 ^ 80 + 2 ^ 27 + 1 : Nat) : Rat)).1 := by
  intro h
  have := congrArg Value.rat h
  rw [double_rounding_nearest_counterexample.2.1, double_rounding_nearest_counterexample.2.2] at this
  exact absurd this (by decide +kernel)

/-- The same with the x87 operations: converting the integer to the x87
format and storing it to `m64fp` (`fild`-like rounding, then `fst`) is not
the direct conversion to binary64. -/
theorem fst64_ofInt_counterexample :
    (fst64 .nearestEven (ofInt .nearestEven (2 ^ 80 + 2 ^ 27 + 1)).1).1.toNat = 0x44F0000000000000 ∧
      (IEEEFloat.Spec.ofInt x86Policy Format.binary64 .nearestEven (2 ^ 80 + 2 ^ 27 + 1)).1.toNat =
        0x44F0000000000001 := by
  constructor <;> decide +kernel

theorem fst64_ofInt_ne :
    (fst64 .nearestEven (ofInt .nearestEven (2 ^ 80 + 2 ^ 27 + 1)).1).1 ≠
      (IEEEFloat.Spec.ofInt x86Policy Format.binary64 .nearestEven (2 ^ 80 + 2 ^ 27 + 1)).1 := by
  intro h
  have h1 := fst64_ofInt_counterexample.1
  have h2 := fst64_ofInt_counterexample.2
  rw [h] at h1
  exact absurd (h1.symm.trans h2) (by decide)

/-! ## Integer conversions -/

open X86Float.SSE (cvttLo cvttHi)

theorem toInt_x87_some {rm : RoundingMode} {w : Nat} {b : Bits fmt} {t : Int}
    (h : IEEEFloat.Spec.toIntRound? fmt rm (cvttLo w) (cvttHi w) b = some t) :
    IEEEFloat.Spec.toInt x87Policy fmt rm true w b =
      (BitVec.ofInt w t, { precision := ((t : Rat) != (decode b).rat) }) := by
  unfold IEEEFloat.Spec.toInt
  simp only [Policy.unpack1, x87Policy, x86Policy, Bool.cond_true]
  rw [h]

theorem toInt_x87_none {rm : RoundingMode} {w : Nat} {b : Bits fmt}
    (h : IEEEFloat.Spec.toIntRound? fmt rm (cvttLo w) (cvttHi w) b = none) :
    IEEEFloat.Spec.toInt x87Policy fmt rm true w b =
      (X86Float.intIndefinite w, { invalid := true }) := by
  unfold IEEEFloat.Spec.toInt
  simp only [Policy.unpack1, x87Policy, x86Policy, Bool.cond_true]
  rw [h]

/-- **`fist` agrees with the specification form**: when `toIntRound?` in the
rounding mode, over the signed `w`-bit range, gives `t`, the result is the
bits of `t`, invalid is not raised, and precision is raised exactly when `t`
is not the operand's value. -/
theorem fist_of_toIntRound? {rm : RoundingMode} {w : Nat} {x : F80} {t : Int}
    (h : toIntRound? rm (cvttLo w) (cvttHi w) x = some t) :
    ∃ q, x.toRat? = some q ∧ (fist rm w x).1 = BitVec.ofInt w t ∧
      (fist rm w x).2.flags = { precision := ((t : Rat) != q) } := by
  rcases Option.eq_none_or_eq_some x.operand with hop | ⟨⟨b, d⟩, hop⟩
  · rw [toIntRound?_of_operand_none hop] at h; cases h
  · rw [toIntRound?_of_operand hop] at h
    have hfin := ((IEEEFloat.Spec.toIntRound?_eq_some_iff _ _ _ _ _).1 h).1
    refine ⟨(decode b).rat, ?_, ?_⟩
    · rw [XBits.toRat?_of_operand hop]; exact Bits.toRat?_of_isFinite hfin
    · rw [fist_of_operand hop, toInt_x87_some h]; exact ⟨rfl, rfl⟩

/-- Otherwise `fist` gives the integer indefinite and raises invalid only. -/
theorem fist_of_toIntRound?_none {rm : RoundingMode} {w : Nat} {x : F80}
    (h : toIntRound? rm (cvttLo w) (cvttHi w) x = none) :
    fist rm w x = (X86Float.intIndefinite w, { flags := { invalid := true } }) := by
  rcases Option.eq_none_or_eq_some x.operand with hop | ⟨⟨b, d⟩, hop⟩
  · exact fist_of_operand_none hop
  · rw [toIntRound?_of_operand hop] at h
    rw [fist_of_operand hop, toInt_x87_none h]; rfl

theorem fisttp_eq (w : Nat) (x : F80) :
    fisttp w x = ((fist .towardZero w x).1, { flags := (fist .towardZero w x).2.flags, c1 := false }) :=
  rfl

/-- **`fisttp` agrees with the specification form `toInt?`** (truncation). -/
theorem fisttp_of_toInt? {w : Nat} {x : F80} {t : Int} (h : toInt? (cvttLo w) (cvttHi w) x = some t) :
    ∃ q, x.toRat? = some q ∧
      fisttp w x = (BitVec.ofInt w t, { flags := { precision := ((t : Rat) != q) } }) := by
  rw [toInt?_eq_toIntRound?] at h
  obtain ⟨q, hq, h1, h2⟩ := fist_of_toIntRound? h
  refine ⟨q, hq, ?_⟩
  rw [fisttp_eq, h1, h2]

theorem fisttp_of_toInt?_none {w : Nat} {x : F80} (h : toInt? (cvttLo w) (cvttHi w) x = none) :
    fisttp w x = (X86Float.intIndefinite w, { flags := { invalid := true } }) := by
  rw [toInt?_eq_toIntRound?] at h
  rw [fisttp_eq, fist_of_toIntRound?_none h]

theorem roundToInt_natCast (rm : RoundingMode) (neg : Bool) (k : Nat) :
    roundToInt rm neg (k : Rat) = k := by
  have hf : (k : Rat).floor = k := by
    rw [← Rat.intCast_natCast, Rat.floor_intCast]
  unfold roundToInt
  simp only [hf, Int.toNat_natCast, Rat.sub_self]
  have h12 : (0 : Rat) < 1 / 2 := by decide +kernel
  cases rm <;> simp [h12]

/-- Rounding a finite value that is an integer gives that integer, in every
mode. -/
theorem roundInt_of_rat_eq_int {f : Format} (rm : RoundingMode) {v : Value f} {n : Int}
    (h : v.rat = n) : IEEEFloat.Spec.roundInt f rm v = n := by
  cases rm
  case towardZero => exact IEEEFloat.Spec.truncate_of_rat_eq_int h
  all_goals
    unfold IEEEFloat.Spec.roundInt
    cases hs : v.sign
    · have h0 := IEEEFloat.Spec.rat_nonneg_of_sign_false hs
      rw [h] at h0
      have hn : 0 ≤ n := by exact_mod_cast h0
      have : v.rat = ((n.toNat : Nat) : Rat) := by
        rw [h, ← Rat.intCast_natCast, Int.toNat_of_nonneg hn]
      simp only [Bool.false_eq_true, ite_false]
      rw [this, roundToInt_natCast, Int.toNat_of_nonneg hn]
    · have h0 := IEEEFloat.Spec.rat_nonpos_of_sign_true hs
      rw [h] at h0
      have hn : n ≤ 0 := by exact_mod_cast h0
      have : -v.rat = ((n.natAbs : Nat) : Rat) := by
        rw [h, ← Rat.intCast_natCast, ← Rat.intCast_neg]
        congr 1; lia
      simp only [ite_true]
      rw [this, roundToInt_natCast]; lia

/-- **The minimum integer is valid.**  An operand whose value is
`-2^(w-1)` converts, in every rounding mode and by `fisttp`, to the bits of
the integer indefinite with no flags at all. -/
theorem fist_intMin {w : Nat} (hw : 1 ≤ w) (rm : RoundingMode) {x : F80}
    (hq : x.toRat? = some ((-(2 ^ (w - 1) : Int) : Int) : Rat)) :
    fist rm w x = (X86Float.intIndefinite w, {}) ∧
      fisttp w x = (X86Float.intIndefinite w, {}) := by
  have key : ∀ rm, fist rm w x = (X86Float.intIndefinite w, {}) := by
    intro rm
    obtain ⟨b, d, hop, hb⟩ := XBits.toRat?_eq_some hq
    obtain ⟨s, be, m, hd⟩ := Bits.exists_finite_of_toRat? hb
    have hfin : b.isFinite = true := by unfold Bits.isFinite; rw [hd]; rfl
    have hr : (decode b).rat = ((-(2 ^ (w - 1) : Int) : Int) : Rat) := by
      unfold Value.rat; unfold Bits.toRat? at hb; rw [hb]; rfl
    have ht : IEEEFloat.Spec.toIntRound? fmt rm (cvttLo w) (cvttHi w) b = some (-(2 ^ (w - 1) : Int)) := by
      rw [IEEEFloat.Spec.toIntRound?_eq_some_iff]
      have := Int.pow_pos (n := 2) (m := w - 1) (by decide)
      exact ⟨hfin, roundInt_of_rat_eq_int rm hr, Int.le_refl _, by unfold cvttHi; lia⟩
    rw [fist_of_operand hop, toInt_x87_some ht, X86Float.SSE.intIndefinite_eq_ofInt hw, hr]
    simp [roundedUpInt]
  refine ⟨key rm, ?_⟩
  rw [fisttp_eq, key]

/-- `fistp m64int` of `-2^63` (`0xC03E 8000000000000000`): the bits of the
integer indefinite, with no flags, in every rounding mode. -/
theorem fist_intMin_64 (rm : RoundingMode) :
    XBits.toRat? (f := fmt) 0xC03E8000000000000000#80 = some (-(2 ^ 63 : Int) : Rat) ∧
      fist rm 64 0xC03E8000000000000000#80 = (0x8000000000000000#64, {}) := by
  refine ⟨by decide +kernel, ?_⟩
  cases rm <;> decide +kernel

/-- `fistp m64int` of `-2^63 - 1`, just out of range: the same bits, with
invalid. -/
theorem fist_intMin_sub_one_64 (rm : RoundingMode) :
    fist rm 64 0xC03E8000000000000001#80 = (0x8000000000000000#64, { flags := { invalid := true } }) := by
  cases rm <;> decide +kernel

/-! ## `C1` -/

theorem abs_ite (q : Rat) : (if q < 0 then -q else q) = q.abs := by
  unfold Rat.abs
  by_cases h : q < 0
  · rw [ite_eq_left h, ite_eq_right (by intro h'; exact absurd h (Rat.not_lt.2 h'))]
  · rw [ite_eq_right h, ite_eq_left (Rat.not_lt.1 h)]

/-- **`C1` of `fst`**: for an operand with a value `q` (canonical or
pseudo-denormal, finite), `C1` is set exactly when precision is raised and the
result is larger in magnitude than `q` (an infinity from an overflow
counts). -/
theorem fstTo_c1 {dst : Format} {rm : RoundingMode} {x : F80} {q : Rat} (hq : x.toRat? = some q) :
    (fstTo dst rm x).2.c1 = true ↔
      (fstTo dst rm x).2.flags.precision = true ∧
        ((fstTo dst rm x).1.isInf = true ∨ q.abs < (decode (fstTo dst rm x).1).rat.abs) := by
  obtain ⟨b, d, hop, hb⟩ := XBits.toRat?_eq_some hq
  have hr : (decode b).rat = q := by
    unfold Value.rat; unfold Bits.toRat? at hb; rw [hb]; rfl
  rw [fstTo_of_operand hop]
  simp only
  rw [hr]
  generalize IEEEFloat.Spec.convert x87StorePolicy rm fmt dst b = r
  unfold roundedUp Bits.isInf
  cases hd : decode r.1 with
  | inf s => simp [Value.isInf]
  | finite s be m => simp [Value.isInf, abs_ite]
  | nan s m =>
    simp only [Value.isInf, Bool.and_false, Bool.false_eq_true, false_or, false_iff, not_and]
    intro _ h
    have : (Value.nan s m : Value dst).rat = 0 := rfl
    rw [this] at h
    exact absurd h (Rat.not_lt.2 Rat.abs_nonneg)

/-- `fst` of an operand without a value (a NaN, an infinity, an unsupported
encoding) raises no precision and clears `C1`. -/
theorem fstTo_c1_of_toRat?_none {dst : Format} {rm : RoundingMode} {x : F80}
    (hx : x.toRat? = none) :
    (fstTo dst rm x).2.flags.precision = false ∧ (fstTo dst rm x).2.c1 = false := by
  rcases Option.eq_none_or_eq_some x.operand with hop | ⟨⟨b, d⟩, hop⟩
  · rw [fstTo_of_operand_none hop]; exact ⟨rfl, rfl⟩
  · have hb : b.toRat? = none := by rw [← XBits.toRat?_of_operand hop]; exact hx
    rw [fstTo_of_operand hop, convert_store]
    rcases Bits.trichotomy b with ⟨hn, -, -⟩ | ⟨hn, hi, -⟩ | ⟨-, -, hfin⟩
    · rw [ite_eq_left hn]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (by rw [hn]; decide), ite_eq_left hi]; exact ⟨rfl, rfl⟩
    · rw [Bits.toRat?_of_isFinite hfin] at hb; cases hb

theorem fst32_c1 {rm : RoundingMode} {x : F80} {q : Rat} (hq : x.toRat? = some q) :
    (fst32 rm x).2.c1 = true ↔
      (fst32 rm x).2.flags.precision = true ∧
        (Bits.isInf (f := Format.binary32) (fst32 rm x).1 = true ∨
          q.abs < (decode (f := Format.binary32) (fst32 rm x).1).rat.abs) :=
  fstTo_c1 hq

theorem fst64_c1 {rm : RoundingMode} {x : F80} {q : Rat} (hq : x.toRat? = some q) :
    (fst64 rm x).2.c1 = true ↔
      (fst64 rm x).2.flags.precision = true ∧
        (Bits.isInf (f := Format.binary64) (fst64 rm x).1 = true ∨
          q.abs < (decode (f := Format.binary64) (fst64 rm x).1).rat.abs) :=
  fstTo_c1 hq

/-- **`C1` of `fist`**: for an operand with a value `q`, `C1` is set exactly
when precision is raised and the integer result is larger in magnitude than
`q`.  (Out of range, neither is set.) -/
theorem fist_c1 {rm : RoundingMode} {w : Nat} {x : F80} {q : Rat} (hq : x.toRat? = some q) :
    (fist rm w x).2.c1 = true ↔
      (fist rm w x).2.flags.precision = true ∧ q.abs < (((fist rm w x).1.toInt : Int) : Rat).abs := by
  obtain ⟨b, d, hop, hb⟩ := XBits.toRat?_eq_some hq
  have hr : (decode b).rat = q := by
    unfold Value.rat; unfold Bits.toRat? at hb; rw [hb]; rfl
  rw [fist_of_operand hop]
  simp only
  rw [hr]
  unfold roundedUpInt
  rw [Grid.abs_intCast, abs_ite]
  simp

/-- `fisttp` clears `C1`, even when it raises precision. -/
theorem fisttp_c1 (w : Nat) (x : F80) : (fisttp w x).2.c1 = false := rfl

/-- `fxam` gives the sign in `C1`. -/
theorem fxam_c1 (x : F80) : (fxam x).2 = x.sign := rfl

/-! ## Class tables of the conversions -/

/-- An unsupported operand of a store: the default NaN of the destination,
with invalid only. -/
theorem fstTo_unsupported {dst : Format} {rm : RoundingMode} {x : F80}
    (h : (cls x).isUnsupported = true) :
    fstTo dst rm x = (NaN.default dst, { flags := { invalid := true } }) :=
  fstTo_of_operand_none ((XBits.operand_eq_none_iff x).2 h)

/-- An unsupported operand of an integer store: the integer indefinite, with
invalid only. -/
theorem fist_unsupported {rm : RoundingMode} {w : Nat} {x : F80}
    (h : (cls x).isUnsupported = true) :
    fist rm w x = (X86Float.intIndefinite w, { flags := { invalid := true } }) :=
  fist_of_operand_none ((XBits.operand_eq_none_iff x).2 h)

theorem fisttp_unsupported {w : Nat} {x : F80} (h : (cls x).isUnsupported = true) :
    fisttp w x = (X86Float.intIndefinite w, { flags := { invalid := true } }) := by
  rw [fisttp_eq, fist_unsupported h]

theorem toIntRound?_unsupported {rm : RoundingMode} {lo hi : Int} {x : F80}
    (h : (cls x).isUnsupported = true) : toIntRound? rm lo hi x = none :=
  toIntRound?_of_operand_none ((XBits.operand_eq_none_iff x).2 h)

theorem toInt?_unsupported {lo hi : Int} {x : F80} (h : (cls x).isUnsupported = true) :
    toInt? lo hi x = none := by
  rw [toInt?_eq_toIntRound?]; exact toIntRound?_unsupported h

private theorem operand_pseudoNormal (x : F80) :
    x.pseudoNormal.operand = some (Bits.ofFields x.sign 1 x.frac, false) := by
  unfold XBits.pseudoNormal; exact XBits.operand_ofCanon _

private theorem operand_pseudoDenormal {x : F80} (h : cls x = .pseudoDenormal) :
    x.operand = some (Bits.ofFields x.sign 1 x.frac, true) :=
  (XBits.operand_eq_some_true_iff x _).2 ⟨h, rfl⟩

/-- A pseudo-denormal operand of a store is its normal (`pseudoNormal`: the
same sign and fraction, biased exponent 1): the same result and flags, and no
denormal-operand flag. -/
theorem fstTo_pseudoDenormal {dst : Format} {rm : RoundingMode} {x : F80}
    (h : cls x = .pseudoDenormal) : fstTo dst rm x = fstTo dst rm x.pseudoNormal := by
  rw [fstTo_of_operand (operand_pseudoDenormal h), fstTo_of_operand (operand_pseudoNormal x)]

theorem fist_pseudoDenormal {rm : RoundingMode} {w : Nat} {x : F80}
    (h : cls x = .pseudoDenormal) : fist rm w x = fist rm w x.pseudoNormal := by
  rw [fist_of_operand (operand_pseudoDenormal h), fist_of_operand (operand_pseudoNormal x)]

theorem fisttp_pseudoDenormal {w : Nat} {x : F80} (h : cls x = .pseudoDenormal) :
    fisttp w x = fisttp w x.pseudoNormal := by
  rw [fisttp_eq, fisttp_eq, fist_pseudoDenormal h]

theorem toIntRound?_pseudoDenormal {rm : RoundingMode} {lo hi : Int} {x : F80}
    (h : cls x = .pseudoDenormal) : toIntRound? rm lo hi x = toIntRound? rm lo hi x.pseudoNormal := by
  rw [toIntRound?_of_operand (operand_pseudoDenormal h),
    toIntRound?_of_operand (operand_pseudoNormal x)]

theorem toInt?_pseudoDenormal {lo hi : Int} {x : F80} (h : cls x = .pseudoDenormal) :
    toInt? lo hi x = toInt? lo hi x.pseudoNormal := by
  rw [toInt?_eq_toIntRound?, toInt?_eq_toIntRound?, toIntRound?_pseudoDenormal h]

/-- A canonical NaN operand of a store: the NaN converted (`NaN.convert`:
sign kept, top fraction bits kept, quieted), invalid exactly for a
signalling NaN, `C1` clear. -/
theorem fstTo_ofCanon_nan {dst : Format} (rm : RoundingMode) {b : Bits fmt} (hb : b.isNaN = true) :
    fstTo dst rm (ofCanon b) = ((NaN.convert fmt dst b).1, { flags := { invalid := b.isSNaN } }) := by
  rw [fstTo_ofCanon, convert_store, ite_eq_left hb]; rfl

/-- A canonical infinity: the infinity of the same sign, no flags. -/
theorem fstTo_ofCanon_inf {dst : Format} (rm : RoundingMode) {b : Bits fmt} (hb : b.isInf = true) :
    fstTo dst rm (ofCanon b) = (IEEEFloat.Spec.inf dst b.sign, {}) := by
  rw [fstTo_ofCanon, convert_store, ite_eq_right (by rw [IEEEFloat.Bits.isNaN_eq_false_of_isInf hb]; decide),
    ite_eq_left hb]; rfl

/-- A canonical zero: the zero of the same sign, no flags. -/
theorem fstTo_ofCanon_zero {dst : Format} (rm : RoundingMode) {b : Bits fmt} (hb : b.isZero = true) :
    fstTo dst rm (ofCanon b) = (IEEEFloat.Spec.zero dst b.sign, {}) := by
  have hfin := IEEEFloat.Bits.isFinite_of_isZero hb
  rw [fstTo_ofCanon, convert_store,
    ite_eq_right (by rw [IEEEFloat.Bits.isNaN_eq_false_of_isFinite hfin]; decide),
    ite_eq_right (by rw [IEEEFloat.Bits.isInf_eq_false_of_isFinite hfin]; decide)]
  unfold IEEEFloat.Spec.finite
  rw [ite_eq_left (IEEEFloat.Spec.rat_eq_zero_of_isZero hb)]; rfl

/-- A canonical finite operand: the conversion rounds its value (with its sign
for a zero), with the flags of the rounding and no denormal-operand flag. -/
theorem fstTo_ofCanon_finite {dst : Format} (rm : RoundingMode) {b : Bits fmt}
    (hb : b.isFinite = true) :
    (fstTo dst rm (ofCanon b)).1 = (IEEEFloat.Spec.finite dst rm (decode b).rat b.sign).1 ∧
      (fstTo dst rm (ofCanon b)).2.flags = (IEEEFloat.Spec.finite dst rm (decode b).rat b.sign).2 := by
  rw [fstTo_ofCanon, convert_store,
    ite_eq_right (by rw [IEEEFloat.Bits.isNaN_eq_false_of_isFinite hb]; decide),
    ite_eq_right (by rw [IEEEFloat.Bits.isInf_eq_false_of_isFinite hb]; decide)]
  exact ⟨rfl, rfl⟩

/-- A canonical NaN or infinity as an integer-store operand: the integer
indefinite with invalid only. -/
theorem fist_ofCanon_of_not_isFinite {rm : RoundingMode} {w : Nat} {b : Bits fmt}
    (hb : b.isFinite = false) :
    fist rm w (ofCanon b) = (X86Float.intIndefinite w, { flags := { invalid := true } }) := by
  apply fist_of_toIntRound?_none
  rw [toIntRound?_of_operand (x := ofCanon b) (XBits.operand_ofCanon b),
    IEEEFloat.Spec.toIntRound?_eq_none_iff]
  rcases Bits.trichotomy b with ⟨hn, -, -⟩ | ⟨-, hi, -⟩ | ⟨-, -, hfin⟩
  · exact .inl hn
  · exact .inr (.inl hi)
  · rw [hfin] at hb; cases hb

theorem fisttp_ofCanon_of_not_isFinite {w : Nat} {b : Bits fmt} (hb : b.isFinite = false) :
    fisttp w (ofCanon b) = (X86Float.intIndefinite w, { flags := { invalid := true } }) := by
  rw [fisttp_eq, fist_ofCanon_of_not_isFinite hb]

/-- The class of a loaded encoding: a NaN loads as a canonical quiet NaN, an
infinity as an infinity, a zero as a zero. -/
theorem cls_fldFrom {src : Format} (hp : src.p ≤ 64) (a : Bits src) :
    (a.isNaN = true → cls (fldFrom src a).1 = .canonical .qnan) ∧
      (a.isInf = true → cls (fldFrom src a).1 = .canonical .infinite) ∧
      (a.isZero = true → cls (fldFrom src a).1 = .canonical .zero) := by
  refine ⟨fun hn => ?_, fun hi => ?_, fun hz => ?_⟩
  · have := (fldFrom_nan hp hn).2.1
    rw [fldFrom_eq]; unfold cls ofCanon; rw [XBits.cls_ofCanon]
    rw [fldFrom_eq] at this; unfold ofCanon at this; rw [XBits.ofCanon_dropJ] at this
    unfold Bits.isQNaN Value.isQNaN at this
    rw [beq_iff_eq] at this
    unfold Bits.cls; rw [this]
  · rw [fldFrom_eq, SSE.convert_table, ite_eq_right (by rw [IEEEFloat.Bits.isNaN_eq_false_of_isInf hi]; decide),
      ite_eq_left hi]
    unfold cls ofCanon; rw [XBits.cls_ofCanon]
    unfold Bits.cls; rw [IEEEFloat.Spec.decode_inf]; rfl
  · have hfin := IEEEFloat.Bits.isFinite_of_isZero hz
    rw [fldFrom_eq, SSE.convert_finite _ _ _ hfin]
    simp only
    unfold IEEEFloat.Spec.finite
    rw [ite_eq_left (IEEEFloat.Spec.rat_eq_zero_of_isZero hz)]
    unfold cls ofCanon; rw [XBits.cls_ofCanon]
    unfold Bits.cls
    rw [decode_encode (show (Value.zero a.sign : Value fmt).Valid from ⟨by decide, by decide⟩)]; rfl

/-- If `m · 2^E = n · 2^F` with `n ≥ 1` and `E + k ≤ F`, then `2^k ≤ m`. -/
private theorem nat_le_of_mul_two_zpow_eq {m n k : Nat} {E F : Int} (hn : 1 ≤ n)
    (hk : E + k ≤ F) (h : (m : Rat) * 2 ^ E = (n : Rat) * 2 ^ F) : 2 ^ k ≤ m := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, F = E + d := ⟨(F - E).toNat, by lia⟩
  rw [hd, RoundInterval.two_zpow_add_nat, ← Rat.mul_assoc] at h
  have h' := congrArg (· / (2 : Rat) ^ E) h
  simp only [Rat.mul_div_cancel (RatPow.two_zpow_ne_zero E)] at h'
  have hm : m = n * 2 ^ d := by exact_mod_cast h'
  have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by lia)
  rw [hm]; exact Nat.le_trans this (Nat.le_mul_of_pos_left _ hn)

/-- **Widening a nonzero finite value gives a canonical normal encoding.**
When the least quantum of the source format is at least the x87 smallest
normal magnitude `2^emin` (binary16, bfloat16, binary32 and binary64), every
nonzero finite source, subnormal or normal, lands on a canonical normal x87
encoding: an x87 encoding with biased exponent zero has magnitude below
`2^emin`. -/
theorem cls_fldFrom_normal {src : Format} (hs : src.WF) (hp : src.p ≤ 64) (he : src.e ≤ 15)
    (hq : fmt.emin ≤ src.emin - src.fracBits) {a : Bits src} (hf : a.isFinite = true)
    (hz : a.isZero = false) : cls (fldFrom src a).1 = .canonical .normal := by
  rw [fldFrom_eq]
  obtain ⟨v, h1, h2, h3, h4, h5⟩ :=
    X86Float.convert_finite hs Format.x87_wf hp he .nearestEven a hf
  rw [h1]; unfold cls ofCanon; rw [XBits.cls_ofCanon]; unfold Bits.cls; rw [decode_encode h2]
  cases v with
  | inf _ => simp [Value.isFinite] at h3
  | nan _ _ => simp [Value.isFinite] at h3
  | finite s be m =>
    by_cases hbe : be = 0
    · exfalso
      subst hbe
      have hm : m < 2 ^ 63 := h2.2
      rw [Spec.decode_eq_of_isFinite hf] at h4 h5
      have hs4 : s = a.sign := h4
      rw [← hs4] at h5
      simp only [Value.toRat?, Option.some.injEq] at h5
      have hc : ((m : Nat) : Rat) * 2 ^ (Value.finite s 0 m : Value fmt).qexp =
          ((Value.finite s a.bexp a.frac : Value src).sig : Rat) *
            2 ^ (Value.finite s a.bexp a.frac : Value src).qexp := by
        have := congrArg (Value.signRat s * ·) h5
        simp only [← Rat.mul_assoc, Value.signRat_mul_self, Rat.one_mul] at this
        exact this
      have hsig : 1 ≤ (Value.finite s a.bexp a.frac : Value src).sig := by
        simp only [Value.sig]
        split
        · rename_i h0
          have : a.frac ≠ 0 := by
            intro h0'
            have hz' : (decode a).isZero = false := hz
            rw [Spec.decode_eq_of_isFinite hf] at hz'
            simp [Value.isZero, Value.cls, h0, h0'] at hz'
          lia
        · have := Nat.one_le_two_pow (n := src.fracBits); lia
      have hE : (Value.finite s 0 m : Value fmt).qexp + (63 : Nat) ≤
          (Value.finite s a.bexp a.frac : Value src).qexp := by
        simp only [Value.qexp]
        simp only [Format.emin] at hq
        have : fmt.bias = 16383 := by decide
        have : fmt.fracBits = 63 := by decide
        lia
      have := nat_le_of_mul_two_zpow_eq hsig hE hc
      lia
    · simp [Value.cls, hbe]

theorem cls_fld32_normal {a : BitVec 32} (hf : Bits.isFinite (f := Format.binary32) a = true)
    (hz : Bits.isZero (f := Format.binary32) a = false) :
    cls (fld32 a).1 = .canonical .normal :=
  cls_fldFrom_normal Format.binary32_wf (by decide) (by decide) (by decide) hf hz

theorem cls_fld64_normal {a : BitVec 64} (hf : Bits.isFinite (f := Format.binary64) a = true)
    (hz : Bits.isZero (f := Format.binary64) a = false) :
    cls (fld64 a).1 = .canonical .normal :=
  cls_fldFrom_normal Format.binary64_wf (by decide) (by decide) (by decide) hf hz

end X87
end X86Float
