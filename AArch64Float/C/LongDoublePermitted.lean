/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.LongDouble
public import AArch64Float.F128.Theory
public import AArch64Float.C.Permitted
public import AArch64Float.C.NaNRel

@[expose] public section

/-!
# The `long double` results are permitted C results

The core contract (`IEEEFloat.C.BinOp.Permitted` and the others,
`IEEEFloat/C/Permitted.lean`) states the results C11 Annex F permits,
relative to the target-independent reference.  This module proves that the
binary128 operations of the C view `AArch64Float.C.LongDouble` give
permitted results:

* `f128Policy` and `f128SqrtPolicy` round and flush as the reference does
  (`f128Policy_sameRounding`): no flushing, no conversion hook;
* every NaN a binary128 operation returns is quiet (`add_isQNaN` …): the
  NaN selection quiets (`F128.selectNaN3_isQNaN`), and both default NaNs,
  `0x7FFF_FFFF_…_FFFF` and `sqrtl`'s `0x7FFF_8000_…_0000`, are quiet; and a
  NaN operand gives a NaN result (`add_isNaN` …);
* so the results agree with the reference on operands that are not
  signalling NaNs, and are permitted: `binEval_permitted` (`+ - * /`,
  `fminl`, `fmaxl`), `unEval_permitted` (`sqrtl`, `-x`, `fabsl`),
  `fmaEval_permitted` (`fmal`), `convertEval_permitted` (between
  `long double` and `float`/`double`, both ways); `-x`, `fabsl` and
  `copysignl` are exact on every operand, signalling NaNs included;
* `fminl`/`fmaxl` raise nothing (`MinMaxFlagsOK`), and their NaN results are
  stated (`fmin_nan_left` …);
* the Annex F conversions to integers are permitted (`annexF_permitted`,
  through `IEEEFloat.C.toInt_permitted`): the bound on a NaN's sign side
  with invalid is one of the unspecified values F.4 allows;
* `long double` against the payload-agnostic NaN relation
  (`IEEEFloat.C.NaNRel`): the arithmetic, `sqrtl`, `fmal`, the
  conversions between formats, `fminl`/`fmaxl`, `-x`, `fabsl`, the
  comparisons and the ordinary-C conversions to integers respect it
  (`NaNRel.add` …); the Annex F conversions to integers do **not**, since
  the runtime's result for a NaN depends on its sign
  (`nanRel_toInt32AnnexF_counterexample`).
-/

namespace AArch64Float
namespace C
namespace LongDouble

open IEEEFloat
open IEEEFloat.C (BinOp UnOp Agree refPolicy ConvertPermitted CopysignPermitted ToIntPermitted
  QuietRel NaNRel)
open F128 (f128Policy f128SqrtPolicy fmt)

/-! ## The binary128 policy rounds as the reference -/

theorem f128Policy_sameRounding : f128Policy.SameRounding refPolicy :=
  ⟨fun _ h => absurd rfl h, rfl, rfl, rfl⟩

theorem f128SqrtPolicy_sameRounding : f128SqrtPolicy.SameRounding refPolicy :=
  ⟨fun _ h => absurd rfl h, rfl, rfl, rfl⟩

/-! ## NaN results are quiet -/

theorem isSNaN_of_isNaN_isQNaN {f : Format} {r : Bits f} (h : r.isNaN = true → r.isQNaN = true) :
    r.isSNaN = false := by
  cases hn : r.isNaN
  · exact isSNaN_false_of_isNaN_false hn
  · exact C.isSNaN_of_isQNaN (h hn)

section
variable (rm : RoundingMode)

theorem add_isQNaN (a b : Bits fmt) (h : (Spec.add f128Policy fmt rm a b).1.isNaN = true) :
    (Spec.add f128Policy fmt rm a b).1.isQNaN = true := by
  cases hn : (Bits.isNaN (f := fmt) a || Bits.isNaN (f := fmt) b)
  · simp only [Bool.or_eq_false_iff] at hn
    rw [Spec.add_eq_defaultNaN F128.nanRules_lawful Format.binary128_wf hn.1 hn.2 h]
    exact F128.softDefaultNaN_isQNaN Format.binary128_wf
  · obtain ⟨r, hr⟩ := F128.nan2_some hn
    rw [F128.add_of_nan2 _ rfl _ hr]; exact C.selectNaN_isQNaN Format.binary128_wf hr

theorem sub_isQNaN (a b : Bits fmt) (h : (Spec.sub f128Policy fmt rm a b).1.isNaN = true) :
    (Spec.sub f128Policy fmt rm a b).1.isQNaN = true := by
  cases hn : (Bits.isNaN (f := fmt) a || Bits.isNaN (f := fmt) b)
  · simp only [Bool.or_eq_false_iff] at hn
    rw [Spec.sub_eq_defaultNaN F128.nanRules_lawful Format.binary128_wf hn.1 hn.2 h]
    exact F128.softDefaultNaN_isQNaN Format.binary128_wf
  · obtain ⟨r, hr⟩ := F128.nan2_some hn
    rw [F128.sub_of_nan2 _ rfl _ hr]; exact C.selectNaN_isQNaN Format.binary128_wf hr

theorem mul_isQNaN (a b : Bits fmt) (h : (Spec.mul f128Policy fmt rm a b).1.isNaN = true) :
    (Spec.mul f128Policy fmt rm a b).1.isQNaN = true := by
  cases hn : (Bits.isNaN (f := fmt) a || Bits.isNaN (f := fmt) b)
  · simp only [Bool.or_eq_false_iff] at hn
    rw [Spec.mul_eq_defaultNaN F128.nanRules_lawful Format.binary128_wf hn.1 hn.2 h]
    exact F128.softDefaultNaN_isQNaN Format.binary128_wf
  · obtain ⟨r, hr⟩ := F128.nan2_some hn
    rw [F128.mul_of_nan2 _ rfl _ hr]; exact C.selectNaN_isQNaN Format.binary128_wf hr

theorem div_isQNaN (a b : Bits fmt) (h : (Spec.div f128Policy fmt rm a b).1.isNaN = true) :
    (Spec.div f128Policy fmt rm a b).1.isQNaN = true := by
  cases hn : (Bits.isNaN (f := fmt) a || Bits.isNaN (f := fmt) b)
  · simp only [Bool.or_eq_false_iff] at hn
    rw [Spec.div_eq_defaultNaN F128.nanRules_lawful Format.binary128_wf hn.1 hn.2 h]
    exact F128.softDefaultNaN_isQNaN Format.binary128_wf
  · obtain ⟨r, hr⟩ := F128.nan2_some hn
    rw [F128.div_of_nan2 _ rfl _ hr]; exact C.selectNaN_isQNaN Format.binary128_wf hr

theorem fma_isQNaN (x y z : Bits fmt) (h : (Spec.fma f128Policy fmt rm x y z).1.isNaN = true) :
    (Spec.fma f128Policy fmt rm x y z).1.isQNaN = true := by
  cases hn : (Bits.isNaN (f := fmt) x || Bits.isNaN (f := fmt) y || Bits.isNaN (f := fmt) z)
  · simp only [Bool.or_eq_false_iff] at hn
    rw [Spec.fma_eq_defaultNaN F128.nanRules_lawful Format.binary128_wf hn.1.1 hn.1.2 hn.2 h]
    exact F128.softDefaultNaN_isQNaN Format.binary128_wf
  · obtain ⟨r, hr⟩ := F128.selectNaN3_isSome hn
    rcases F128.fma_of_nan3 f128Policy rfl rm hr with e | e <;> rw [e]
    · exact F128.selectNaN3_isQNaN Format.binary128_wf hr
    · exact F128.softDefaultNaN_isQNaN Format.binary128_wf

theorem sqrt_isQNaN (a : Bits fmt) (h : (Spec.sqrt f128SqrtPolicy fmt rm a).1.isNaN = true) :
    (Spec.sqrt f128SqrtPolicy fmt rm a).1.isQNaN = true := by
  rw [F128.sqrt_eq_a64 rm a] at h ⊢
  exact C.isQNaN_of_not_isSNaN h (C.sqrt_isSNaN Format.binary128_wf Env.default rm a)

theorem convert_isSNaN {src dst : Format} (hdst : dst.WF) (a : Bits src) :
    (Spec.convert f128Policy rm src dst a).1.isSNaN = false := by
  rw [F128.convert_eq_a64]; exact C.convert_isSNaN hdst Env.default rfl rm a

/-! ### A NaN operand gives a NaN -/

theorem add_isNaN (a b : Bits fmt) (h : (Bits.isNaN (f := fmt) a || Bits.isNaN (f := fmt) b) = true) :
    (Spec.add f128Policy fmt rm a b).1.isNaN = true := by
  obtain ⟨r, hr⟩ := F128.nan2_some h
  rw [F128.add_of_nan2 _ rfl _ hr]; exact C.isNaN_of_isQNaN (C.selectNaN_isQNaN Format.binary128_wf hr)
theorem sub_isNaN (a b : Bits fmt) (h : (Bits.isNaN (f := fmt) a || Bits.isNaN (f := fmt) b) = true) :
    (Spec.sub f128Policy fmt rm a b).1.isNaN = true := by
  obtain ⟨r, hr⟩ := F128.nan2_some h
  rw [F128.sub_of_nan2 _ rfl _ hr]; exact C.isNaN_of_isQNaN (C.selectNaN_isQNaN Format.binary128_wf hr)
theorem mul_isNaN (a b : Bits fmt) (h : (Bits.isNaN (f := fmt) a || Bits.isNaN (f := fmt) b) = true) :
    (Spec.mul f128Policy fmt rm a b).1.isNaN = true := by
  obtain ⟨r, hr⟩ := F128.nan2_some h
  rw [F128.mul_of_nan2 _ rfl _ hr]; exact C.isNaN_of_isQNaN (C.selectNaN_isQNaN Format.binary128_wf hr)
theorem div_isNaN (a b : Bits fmt) (h : (Bits.isNaN (f := fmt) a || Bits.isNaN (f := fmt) b) = true) :
    (Spec.div f128Policy fmt rm a b).1.isNaN = true := by
  obtain ⟨r, hr⟩ := F128.nan2_some h
  rw [F128.div_of_nan2 _ rfl _ hr]; exact C.isNaN_of_isQNaN (C.selectNaN_isQNaN Format.binary128_wf hr)

theorem fma_isNaN (x y z : Bits fmt)
    (h : (Bits.isNaN (f := fmt) x || Bits.isNaN (f := fmt) y || Bits.isNaN (f := fmt) z) = true) :
    (Spec.fma f128Policy fmt rm x y z).1.isNaN = true := by
  obtain ⟨r, hr⟩ := F128.selectNaN3_isSome h
  rcases F128.fma_of_nan3 f128Policy rfl rm hr with e | e <;> rw [e]
  · exact C.isNaN_of_isQNaN (F128.selectNaN3_isQNaN Format.binary128_wf hr)
  · exact F128.softDefaultNaN_isNaN Format.binary128_wf

theorem sqrt_isNaN (a : Bits fmt) (h : Bits.isNaN (f := fmt) a = true) :
    (Spec.sqrt f128SqrtPolicy fmt rm a).1.isNaN = true := by
  rw [F128.sqrt_eq_a64 rm a]; exact C.sqrt_isNaN Format.binary128_wf Env.default rm a h

theorem convert_isNaN {src dst : Format} (hdst : dst.WF) (a : Bits src) (h : a.isNaN = true) :
    (Spec.convert f128Policy rm src dst a).1.isNaN = true := by
  rw [F128.convert_eq_a64]; exact C.convert_isNaN hdst Env.default rfl rm a h

end

/-! ## The evaluation of the C operations -/

/-- The binary operations of the C view. -/
def binEval : BinOp → Bits fmt → Bits fmt → Bits fmt
  | .add => add | .sub => sub | .mul => mul | .div => div | .fmin => fmin | .fmax => fmax

/-- The unary operations of the C view. -/
def unEval : UnOp → Bits fmt → Bits fmt
  | .sqrt => sqrt | .neg => neg | .fabs => fabs

/-- Conversions between formats at round to nearest even under `f128Policy`:
`toFloat`, `toDouble`, `ofFloat`, `ofDouble` are its instances. -/
def convertEval (src dst : Format) (a : Bits src) : Bits dst :=
  (Spec.convert f128Policy .nearestEven src dst a).1

@[csimp] theorem convertEval_eq_fast : @convertEval = @Fast.C.LongDouble.convertEval := by
  funext src dst a; exact congrArg Prod.fst (Fast.F128.conv_spec src dst .nearestEven a).symm

theorem toFloat_eq (a : Bits fmt) : (toFloat a).toBits = convertEval fmt Format.binary32 a := rfl
theorem toDouble_eq (a : Bits fmt) : (toDouble a).toBits = convertEval fmt Format.binary64 a := rfl
theorem ofFloat_eq (a : F32) : ofFloat a = convertEval Format.binary32 fmt a.toBits := rfl
theorem ofDouble_eq (a : F64) : ofDouble a = convertEval Format.binary64 fmt a.toBits := rfl

/-! ## `fminl` and `fmaxl` -/

theorem fmin_isSNaN {f : Format} (hf : f.WF) (a b : Bits f) : (IEEEFloat.C.fmin a b).isSNaN = false := by
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rcases C.fmin_zeros hz.1 hz.2 with h | h <;> rw [h]
    · exact C.isSNaN_of_decode_isZero hz.1
    · exact C.isSNaN_of_decode_isZero hz.2
  have hz' : (a.isZero && b.isZero) = false := by
    cases h1 : a.isZero <;> cases h2 : b.isZero <;> simp_all
  unfold IEEEFloat.C.fmin
  cases hna : a.isNaN <;> cases hnb : b.isNaN <;>
    simp only [hz', Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
  · split
    · exact isSNaN_false_of_isNaN_false hnb
    · exact isSNaN_false_of_isNaN_false hna
  · exact isSNaN_false_of_isNaN_false hna
  · exact isSNaN_false_of_isNaN_false hnb
  · exact C.isSNaN_of_isQNaN (C.quiet_isQNaN hf hna)

theorem fmax_isSNaN {f : Format} (hf : f.WF) (a b : Bits f) : (IEEEFloat.C.fmax a b).isSNaN = false := by
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rcases C.fmax_zeros hz.1 hz.2 with h | h <;> rw [h]
    · exact C.isSNaN_of_decode_isZero hz.1
    · exact C.isSNaN_of_decode_isZero hz.2
  have hz' : (a.isZero && b.isZero) = false := by
    cases h1 : a.isZero <;> cases h2 : b.isZero <;> simp_all
  unfold IEEEFloat.C.fmax
  cases hna : a.isNaN <;> cases hnb : b.isNaN <;>
    simp only [hz', Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
  · split
    · exact isSNaN_false_of_isNaN_false hnb
    · exact isSNaN_false_of_isNaN_false hna
  · exact isSNaN_false_of_isNaN_false hna
  · exact isSNaN_false_of_isNaN_false hnb
  · exact C.isSNaN_of_isQNaN (C.quiet_isQNaN hf hna)

/-- `fminl(x, NaN) = x` for a non-NaN `x`. -/
theorem fmin_nan_right {a b : Bits fmt} (ha : Bits.isNaN (f := fmt) a = false)
    (hb : Bits.isNaN (f := fmt) b = true) : fmin a b = a := by
  unfold fmin IEEEFloat.C.fmin; simp [ha, hb]; rfl
/-- `fminl(NaN, y) = y` for a non-NaN `y`. -/
theorem fmin_nan_left {a b : Bits fmt} (ha : Bits.isNaN (f := fmt) a = true)
    (hb : Bits.isNaN (f := fmt) b = false) : fmin a b = b := by
  unfold fmin IEEEFloat.C.fmin; simp [ha, hb]; rfl
/-- Two NaNs: `fminl` is the first quieted (sign and payload kept). -/
theorem fmin_nan_nan {a b : Bits fmt} (ha : Bits.isNaN (f := fmt) a = true)
    (hb : Bits.isNaN (f := fmt) b = true) : fmin a b = Bits.quiet (f := fmt) a := by
  unfold fmin IEEEFloat.C.fmin; simp [ha, hb]; rfl
theorem fmax_nan_right {a b : Bits fmt} (ha : Bits.isNaN (f := fmt) a = false)
    (hb : Bits.isNaN (f := fmt) b = true) : fmax a b = a := by
  unfold fmax IEEEFloat.C.fmax; simp [ha, hb]; rfl
theorem fmax_nan_left {a b : Bits fmt} (ha : Bits.isNaN (f := fmt) a = true)
    (hb : Bits.isNaN (f := fmt) b = false) : fmax a b = b := by
  unfold fmax IEEEFloat.C.fmax; simp [ha, hb]; rfl
theorem fmax_nan_nan {a b : Bits fmt} (ha : Bits.isNaN (f := fmt) a = true)
    (hb : Bits.isNaN (f := fmt) b = true) : fmax a b = Bits.quiet (f := fmt) a := by
  unfold fmax IEEEFloat.C.fmax; simp [ha, hb]; rfl

/-- `fminl(−0, +0) = fminl(+0, −0) = −0`, `fmaxl(−0, +0) = fmaxl(+0, −0) = +0`. -/
theorem fmin_fmax_zeros :
    fmin 0x80000000000000000000000000000000#128 0 = 0x80000000000000000000000000000000#128 ∧
      fmin 0 0x80000000000000000000000000000000#128 = 0x80000000000000000000000000000000#128 ∧
      fmax 0x80000000000000000000000000000000#128 0 = 0 ∧
      fmax 0 0x80000000000000000000000000000000#128 = 0 := by decide +kernel

/-- `fminl` and `fmaxl` raise no exception: the flags they raise, none, are
within C's contract (`MinMaxFlagsOK`) for every operand. -/
theorem minMaxFlagsOK (a b : Bits fmt) : MinMaxFlagsOK (f := fmt) a b {} = true := by
  unfold MinMaxFlagsOK; simp

/-! ## Agreement with the reference -/

/-- Off signalling NaNs, the binary operations agree with the reference. -/
theorem binEval_agree (op : BinOp) (a b : Bits fmt) :
    Agree (f := fmt) (binEval op a b) (BinOp.ref fmt op a b) := by
  have hf := Format.binary128_wf
  have hP := F128.nanRules_lawful
  have hR := f128Policy_sameRounding
  cases op
  · exact IEEEFloat.C.add_agree hP hR hf .nearestEven a b (add_isNaN _ a b)
  · exact IEEEFloat.C.sub_agree hP hR hf .nearestEven a b (sub_isNaN _ a b)
  · exact IEEEFloat.C.mul_agree hP hR hf .nearestEven a b (mul_isNaN _ a b)
  · exact IEEEFloat.C.div_agree hP hR hf .nearestEven a b (div_isNaN _ a b)
  · exact Agree.refl _
  · exact Agree.refl _

theorem binEval_isSNaN (op : BinOp) (a b : Bits fmt) : Bits.isSNaN (f := fmt) (binEval op a b) = false := by
  cases op
  · exact isSNaN_of_isNaN_isQNaN (add_isQNaN _ a b)
  · exact isSNaN_of_isNaN_isQNaN (sub_isQNaN _ a b)
  · exact isSNaN_of_isNaN_isQNaN (mul_isQNaN _ a b)
  · exact isSNaN_of_isNaN_isQNaN (div_isQNaN _ a b)
  · exact fmin_isSNaN Format.binary128_wf a b
  · exact fmax_isSNaN Format.binary128_wf a b

theorem binEval_zeroTie (op : BinOp) (a b : Bits fmt) (hz : op.zeroTie (f := fmt) a b = true) :
    binEval op a b = a ∨ binEval op a b = b := by
  have ⟨ha, hb⟩ := IEEEFloat.C.BinOp.isZero_of_zeroTie hz
  unfold BinOp.zeroTie at hz
  cases op <;> simp at hz
  · exact C.fmin_zeros ha hb
  · exact C.fmax_zeros ha hb

/-! ## The `long double` results are permitted -/

/-- **`+ - * /`, `fminl`, `fmaxl` give permitted results.** -/
theorem binEval_permitted (op : BinOp) (a b : Bits fmt) :
    BinOp.Permitted (f := fmt) op a b (binEval op a b) :=
  C.binPermitted_of_agree (binEval_isSNaN op a b) (binEval_zeroTie op a b)
    fun _ _ => binEval_agree op a b

/-- **`sqrtl`, `-x` and `fabsl` give permitted results** (`-x` and `fabsl`
exact on every operand). -/
theorem unEval_permitted (op : UnOp) (a : Bits fmt) : UnOp.Permitted (f := fmt) op a (unEval op a) := by
  refine IEEEFloat.C.UnOp.permitted_of_agree (eval := unEval) (fun op a hop => ?_)
    (fun op a hop => ?_) (fun op a _ _ => ?_) op a
  · cases op
    · exact isSNaN_of_isNaN_isQNaN (sqrt_isQNaN _ a)
    · cases hop
    · cases hop
  · cases op
    · cases hop
    · rfl
    · rfl
  · cases op
    · exact IEEEFloat.C.sqrt_agree sqrtNaNRules_lawful' f128SqrtPolicy_sameRounding
        Format.binary128_wf .nearestEven a (sqrt_isNaN _ a)
    · exact Agree.refl _
    · exact Agree.refl _
where
  sqrtNaNRules_lawful' : f128SqrtPolicy.nan.Lawful := F128.sqrtNaNRules_lawful

/-- **`fmal` gives permitted results.** -/
theorem fmaEval_permitted (x y z : Bits fmt) : IEEEFloat.C.FmaPermitted (f := fmt) x y z (fma x y z) :=
  IEEEFloat.C.fmaPermitted_of_agree (isSNaN_of_isNaN_isQNaN (fma_isQNaN _ x y z)) fun _ =>
    IEEEFloat.C.fma_agree F128.nanRules_lawful f128Policy_sameRounding Format.binary128_wf
      .nearestEven x y z (fma_isNaN _ x y z)

/-- **Conversions between different formats give permitted results.** -/
theorem convertEval_permitted {src dst : Format} (hsrc : src.WF) (hdst : dst.WF) (hne : src ≠ dst)
    (a : Bits src) : ConvertPermitted src dst a (convertEval src dst a) :=
  IEEEFloat.C.convertPermitted_of_agree (fun _ _ => convert_isSNaN _ hdst a)
    (fun e => absurd e hne) fun _ _ =>
      IEEEFloat.C.convert_agree f128Policy_sameRounding hsrc hdst .nearestEven a
        (convert_isNaN _ hdst a)

/-! ### On `long double` -/

/-- `BinOp.Permitted` on `long double`. -/
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop := BinOp.Permitted (f := fmt) op a b r
/-- `UnOp.Permitted` on `long double`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop := UnOp.Permitted (f := fmt) op a r
/-- `C.FmaPermitted` on `long double`. -/
abbrev FmaPermitted (x y z r : T) : Prop := IEEEFloat.C.FmaPermitted (f := fmt) x y z r
/-- The results C permits for `(float) a`. -/
abbrev ToFloatPermitted (a : T) (r : BitVec 32) : Prop := ConvertPermitted fmt Format.binary32 a r
/-- The results C permits for `(double) a`. -/
abbrev ToDoublePermitted (a : T) (r : BitVec 64) : Prop := ConvertPermitted fmt Format.binary64 a r
/-- The results C permits for `(long double) f`. -/
abbrev OfFloatPermitted (a : BitVec 32) (r : T) : Prop := ConvertPermitted Format.binary32 fmt a r
/-- The results C permits for `(long double) d`. -/
abbrev OfDoublePermitted (a : BitVec 64) (r : T) : Prop := ConvertPermitted Format.binary64 fmt a r

instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := fmt) op a b r
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := fmt) op a r
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  IEEEFloat.C.decFmaPermitted (f := fmt) x y z r
instance (a : T) (r : BitVec 32) : Decidable (ToFloatPermitted a r) :=
  IEEEFloat.C.decConvertPermitted fmt Format.binary32 a r
instance (a : T) (r : BitVec 64) : Decidable (ToDoublePermitted a r) :=
  IEEEFloat.C.decConvertPermitted fmt Format.binary64 a r
instance (a : BitVec 32) (r : T) : Decidable (OfFloatPermitted a r) :=
  IEEEFloat.C.decConvertPermitted Format.binary32 fmt a r
instance (a : BitVec 64) (r : T) : Decidable (OfDoublePermitted a r) :=
  IEEEFloat.C.decConvertPermitted Format.binary64 fmt a r

/-- **The `long double` operations of the C view give permitted results.** -/
theorem permitted (a b c : Bits fmt) (x : F32) (d : F64) :
    BinPermitted .add a b (add a b) ∧ BinPermitted .sub a b (sub a b) ∧
    BinPermitted .mul a b (mul a b) ∧ BinPermitted .div a b (div a b) ∧
    BinPermitted .fmin a b (fmin a b) ∧ BinPermitted .fmax a b (fmax a b) ∧
    UnPermitted .sqrt a (sqrt a) ∧ FmaPermitted a b c (fma a b c) ∧
    UnPermitted .neg a (neg a) ∧ UnPermitted .fabs a (fabs a) ∧
    ToFloatPermitted a (toFloat a).toBits ∧ ToDoublePermitted a (toDouble a).toBits ∧
    OfFloatPermitted x.toBits (ofFloat x) ∧ OfDoublePermitted d.toBits (ofDouble d) :=
  ⟨binEval_permitted .add a b, binEval_permitted .sub a b, binEval_permitted .mul a b,
   binEval_permitted .div a b, binEval_permitted .fmin a b, binEval_permitted .fmax a b,
   unEval_permitted .sqrt a, fmaEval_permitted a b c, unEval_permitted .neg a,
   unEval_permitted .fabs a,
   convertEval_permitted Format.binary128_wf Format.binary32_wf (by decide) a,
   convertEval_permitted Format.binary128_wf Format.binary64_wf (by decide) a,
   convertEval_permitted Format.binary32_wf Format.binary128_wf (by decide) x.toBits,
   convertEval_permitted Format.binary64_wf Format.binary128_wf (by decide) d.toBits⟩

/-- **`copysignl` and the Annex F conversions to integers are permitted**:
the runtime's saturating results, a NaN by its sign, with invalid, are
among the unspecified values F.4 allows. -/
theorem annexF_permitted (a b : Bits fmt) :
    CopysignPermitted (f := fmt) a b (copysign a b) ∧
    ToIntPermitted (f := fmt) true 32 a (toInt32AnnexF a).1 (toInt32AnnexF a).2 ∧
    ToIntPermitted (f := fmt) true 64 a (toInt64AnnexF a).1 (toInt64AnnexF a).2 ∧
    ToIntPermitted (f := fmt) true 128 a (toInt128AnnexF a).1 (toInt128AnnexF a).2 ∧
    ToIntPermitted (f := fmt) false 32 a (toUInt32AnnexF a).1 (toUInt32AnnexF a).2 ∧
    ToIntPermitted (f := fmt) false 64 a (toUInt64AnnexF a).1 (toUInt64AnnexF a).2 ∧
    ToIntPermitted (f := fmt) false 128 a (toUInt128AnnexF a).1 (toUInt128AnnexF a).2 :=
  have p := IEEEFloat.C.toInt_permitted (f := fmt) f128Policy rfl (fun _ _ _ => ⟨rfl, rfl⟩)
  ⟨IEEEFloat.C.copysign_permitted (f := fmt) a b, p true 32 a, p true 64 a, p true 128 a,
   p false 32 a, p false 64 a, p false 128 a⟩

/-! ### Outside the contract -/

/-- `0/0` permits any quiet NaN, not a signalling one or a number. -/
example : BinPermitted .div 0 0 (div 0 0) ∧ ¬ BinPermitted .div 0 0 0x7FFF0000000000000000000000000001 ∧
    ¬ BinPermitted .div 0 0 0 := by decide +kernel

/-- `fminl(1, qNaN)` permits only `1`. -/
example : ¬ BinPermitted .fmin 0x3FFF0000000000000000000000000000 0x7FFF8000000000000000000000000000
    0x7FFF8000000000000000000000000000 := by decide +kernel

/-- A wrapping `(int) 2^40` without invalid is not permitted. -/
example : ¬ ToIntPermitted (f := fmt) true 32 (0x40270000000000000000000000000000 : Bits fmt) 0#32 {} := by
  decide +kernel

/-! ## The payload-agnostic NaN relation -/

namespace NaNRel

private theorem or_left {x y : Bool} (h : x = true) : (x || y) = true := by rw [h]; rfl
private theorem or_right {x y : Bool} (h : y = true) : (x || y) = true := by rw [h, Bool.or_true]

variable {a a' b b' c c' : Bits fmt}

theorem add (ha : NaNRel (f := fmt) a a') (hb : NaNRel (f := fmt) b b') :
    NaNRel (f := fmt) (LongDouble.add a b) (LongDouble.add a' b') :=
  IEEEFloat.C.NaNRel.map₂ (f := fmt) (fun a b : Bits fmt => LongDouble.add a b) (fun a b h => add_isNaN _ a b (or_left h))
    (fun a b h => add_isNaN _ a b (or_right h)) ha hb
theorem sub (ha : NaNRel (f := fmt) a a') (hb : NaNRel (f := fmt) b b') :
    NaNRel (f := fmt) (LongDouble.sub a b) (LongDouble.sub a' b') :=
  IEEEFloat.C.NaNRel.map₂ (f := fmt) (fun a b : Bits fmt => LongDouble.sub a b) (fun a b h => sub_isNaN _ a b (or_left h))
    (fun a b h => sub_isNaN _ a b (or_right h)) ha hb
theorem mul (ha : NaNRel (f := fmt) a a') (hb : NaNRel (f := fmt) b b') :
    NaNRel (f := fmt) (LongDouble.mul a b) (LongDouble.mul a' b') :=
  IEEEFloat.C.NaNRel.map₂ (f := fmt) (fun a b : Bits fmt => LongDouble.mul a b) (fun a b h => mul_isNaN _ a b (or_left h))
    (fun a b h => mul_isNaN _ a b (or_right h)) ha hb
theorem div (ha : NaNRel (f := fmt) a a') (hb : NaNRel (f := fmt) b b') :
    NaNRel (f := fmt) (LongDouble.div a b) (LongDouble.div a' b') :=
  IEEEFloat.C.NaNRel.map₂ (f := fmt) (fun a b : Bits fmt => LongDouble.div a b) (fun a b h => div_isNaN _ a b (or_left h))
    (fun a b h => div_isNaN _ a b (or_right h)) ha hb
theorem sqrt (ha : NaNRel (f := fmt) a a') :
    NaNRel (f := fmt) (LongDouble.sqrt a) (LongDouble.sqrt a') :=
  IEEEFloat.C.NaNRel.map₁ (f := fmt) (g := fmt) (fun a : Bits fmt => LongDouble.sqrt a) (fun a h => sqrt_isNaN _ a h) ha
theorem fma (ha : NaNRel (f := fmt) a a') (hb : NaNRel (f := fmt) b b') (hc : NaNRel (f := fmt) c c') :
    NaNRel (f := fmt) (LongDouble.fma a b c) (LongDouble.fma a' b' c') :=
  IEEEFloat.C.NaNRel.map₃ (f := fmt) (fun a b c : Bits fmt => LongDouble.fma a b c)
    (fun a b c h => fma_isNaN _ a b c (by rw [h]; rfl))
    (fun a b c h => fma_isNaN _ a b c (by rw [h, Bool.or_true]; rfl))
    (fun a b c h => fma_isNaN _ a b c (by rw [h, Bool.or_true]))
    ha hb hc
theorem neg (ha : NaNRel (f := fmt) a a') : NaNRel (f := fmt) (LongDouble.neg a) (LongDouble.neg a') :=
  C.NaNRel.fneg ha
theorem fabs (ha : NaNRel (f := fmt) a a') :
    NaNRel (f := fmt) (LongDouble.fabs a) (LongDouble.fabs a') :=
  C.NaNRel.fabs ha
theorem fmin (ha : NaNRel (f := fmt) a a') (hb : NaNRel (f := fmt) b b') :
    NaNRel (f := fmt) (LongDouble.fmin a b) (LongDouble.fmin a' b') :=
  C.fmin_nanRel Format.binary128_wf ha hb
theorem fmax (ha : NaNRel (f := fmt) a a') (hb : NaNRel (f := fmt) b b') :
    NaNRel (f := fmt) (LongDouble.fmax a b) (LongDouble.fmax a' b') :=
  C.fmax_nanRel Format.binary128_wf ha hb

/-- Conversions between formats respect `NaNRel`. -/
theorem convert {src dst : Format} (hdst : dst.WF) {x x' : Bits src} (h : NaNRel x x') :
    NaNRel (convertEval src dst x) (convertEval src dst x') :=
  IEEEFloat.C.NaNRel.map₁ (convertEval src dst) (fun a h => convert_isNaN _ hdst a h) h

/-- The comparisons do not observe NaN payloads, signs or kinds. -/
theorem cmp (ha : NaNRel (f := fmt) a a') (hb : NaNRel (f := fmt) b b') :
    F128.cmp a b = F128.cmp a' b' := by
  unfold F128.cmp; rw [F128.compareWith_eq false a b, F128.compareWith_eq false a' b']
  exact C.NaNRel.compare Env.default rfl false ha hb

theorem cmpPred (p : CmpPred) (ha : NaNRel (f := fmt) a a') (hb : NaNRel (f := fmt) b b') :
    LongDouble.cmpPred p a b = LongDouble.cmpPred p a' b' := by
  unfold LongDouble.cmpPred; rw [cmp ha hb]

/-- The ordinary-C conversions to integers do not observe NaNs (they are
`none` on every NaN). -/
theorem toInt32? (ha : NaNRel (f := fmt) a a') : LongDouble.toInt32? a = LongDouble.toInt32? a' := by
  unfold LongDouble.toInt32? F128.toInt32?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toInt64? (ha : NaNRel (f := fmt) a a') : LongDouble.toInt64? a = LongDouble.toInt64? a' := by
  unfold LongDouble.toInt64? F128.toInt64?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toInt128? (ha : NaNRel (f := fmt) a a') :
    LongDouble.toInt128? a = LongDouble.toInt128? a' := by
  unfold LongDouble.toInt128? F128.toInt128?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toUInt32? (ha : NaNRel (f := fmt) a a') : LongDouble.toUInt32? a = LongDouble.toUInt32? a' := by
  unfold LongDouble.toUInt32? F128.toUInt32?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toUInt64? (ha : NaNRel (f := fmt) a a') : LongDouble.toUInt64? a = LongDouble.toUInt64? a' := by
  unfold LongDouble.toUInt64? F128.toUInt64?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toUInt128? (ha : NaNRel (f := fmt) a a') :
    LongDouble.toUInt128? a = LongDouble.toUInt128? a' := by
  unfold LongDouble.toUInt128? F128.toUInt128?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]

end NaNRel

/-- **The Annex F conversions to integers do not respect `NaNRel`**: `+qNaN`
and `-qNaN` are related, but `(int) +qNaN` is `INT_MAX` and `(int) -qNaN`
is `INT_MIN`. -/
theorem nanRel_toInt32AnnexF_counterexample :
    NaNRel (f := fmt) 0x7FFF8000000000000000000000000000 0xFFFF8000000000000000000000000000 ∧
      (toInt32AnnexF 0x7FFF8000000000000000000000000000).1 ≠
        (toInt32AnnexF 0xFFFF8000000000000000000000000000).1 := by decide +kernel

end LongDouble
end C
end AArch64Float
