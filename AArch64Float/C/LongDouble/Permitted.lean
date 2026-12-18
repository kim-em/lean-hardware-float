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
  `fma_permitted` (`fmal`), `convertEval_permitted` (between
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

/-- The binary operations of the C view on the bit patterns. -/
def binBits : BinOp → Bits fmt → Bits fmt → Bits fmt
  | .add => fun a b => (Spec.add f128Policy fmt .nearestEven a b).1
  | .sub => fun a b => (Spec.sub f128Policy fmt .nearestEven a b).1
  | .mul => fun a b => (Spec.mul f128Policy fmt .nearestEven a b).1
  | .div => fun a b => (Spec.div f128Policy fmt .nearestEven a b).1
  | .fmin => IEEEFloat.C.fmin | .fmax => IEEEFloat.C.fmax

/-- The unary operations of the C view on the bit patterns. -/
def unBits : UnOp → Bits fmt → Bits fmt
  | .sqrt => fun a => (Spec.sqrt f128SqrtPolicy fmt .nearestEven a).1
  | .neg => Spec.neg fmt | .fabs => Spec.abs fmt

/-- The binary operations of the C view. -/
def binEval : BinOp → T → T → T
  | .add => add | .sub => sub | .mul => mul | .div => div | .fmin => fmin | .fmax => fmax

/-- The unary operations of the C view. -/
def unEval : UnOp → T → T
  | .sqrt => sqrt | .neg => neg | .fabs => fabs

theorem toBits_binEval (op : BinOp) (a b : T) :
    (binEval op a b).toBits = binBits op a.toBits b.toBits := by
  cases op <;> exact F128.toBits_ofBits _

theorem toBits_unEval (op : UnOp) (a : T) : (unEval op a).toBits = unBits op a.toBits := by
  cases op <;> exact F128.toBits_ofBits _

theorem toBits_fma (x y z : T) :
    (fma x y z).toBits = (Spec.fma f128Policy fmt .nearestEven x.toBits y.toBits z.toBits).1 :=
  F128.toBits_ofBits _

/-- Conversions between formats at round to nearest even under `f128Policy`:
`toFloat`, `toDouble`, `ofFloat`, `ofDouble` are its instances. -/
def convertEval (src dst : Format) (a : Bits src) : Bits dst :=
  (Spec.convert f128Policy .nearestEven src dst a).1

@[csimp] theorem convertEval_eq_fast : @convertEval = @Fast.C.LongDouble.convertEval := by
  funext src dst a; exact congrArg Prod.fst (Fast.F128.conv_spec src dst .nearestEven a).symm

theorem toFloat_eq (a : T) : (toFloat a).toBits = convertEval fmt Format.binary32 a.toBits := rfl
theorem toDouble_eq (a : T) : (toDouble a).toBits = convertEval fmt Format.binary64 a.toBits := rfl
theorem ofFloat_eq (a : F32) : (ofFloat a).toBits = convertEval Format.binary32 fmt a.toBits :=
  F128.toBits_ofBits _
theorem ofDouble_eq (a : F64) : (ofDouble a).toBits = convertEval Format.binary64 fmt a.toBits :=
  F128.toBits_ofBits _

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
theorem fmin_nan_right {a b : T} (ha : a.isNaN = false) (hb : b.isNaN = true) : fmin a b = a := by
  rw [F128.isNaN_def] at ha hb
  unfold fmin IEEEFloat.C.fmin; simp [ha, hb]
/-- `fminl(NaN, y) = y` for a non-NaN `y`. -/
theorem fmin_nan_left {a b : T} (ha : a.isNaN = true) (hb : b.isNaN = false) : fmin a b = b := by
  rw [F128.isNaN_def] at ha hb
  unfold fmin IEEEFloat.C.fmin; simp [ha, hb]
/-- Two NaNs: `fminl` is the first quieted (sign and payload kept). -/
theorem fmin_nan_nan {a b : T} (ha : a.isNaN = true) (hb : b.isNaN = true) :
    fmin a b = F128.ofBits (Bits.quiet (f := fmt) a.toBits) := by
  rw [F128.isNaN_def] at ha hb
  unfold fmin IEEEFloat.C.fmin; simp [ha, hb]
theorem fmax_nan_right {a b : T} (ha : a.isNaN = false) (hb : b.isNaN = true) : fmax a b = a := by
  rw [F128.isNaN_def] at ha hb
  unfold fmax IEEEFloat.C.fmax; simp [ha, hb]
theorem fmax_nan_left {a b : T} (ha : a.isNaN = true) (hb : b.isNaN = false) : fmax a b = b := by
  rw [F128.isNaN_def] at ha hb
  unfold fmax IEEEFloat.C.fmax; simp [ha, hb]
theorem fmax_nan_nan {a b : T} (ha : a.isNaN = true) (hb : b.isNaN = true) :
    fmax a b = F128.ofBits (Bits.quiet (f := fmt) a.toBits) := by
  rw [F128.isNaN_def] at ha hb
  unfold fmax IEEEFloat.C.fmax; simp [ha, hb]

/-- `fminl(−0, +0) = fminl(+0, −0) = −0`, `fmaxl(−0, +0) = fmaxl(+0, −0) = +0`. -/
theorem fmin_fmax_zeros :
    let nz := F128.ofBits 0x80000000000000000000000000000000#128
    let pz := F128.ofBits 0
    fmin nz pz = nz ∧ fmin pz nz = nz ∧ fmax nz pz = pz ∧ fmax pz nz = pz := by decide +kernel

/-- `fminl` and `fmaxl` raise no exception: the flags they raise, none, are
within C's contract (`MinMaxFlagsOK`) for every operand. -/
theorem minMaxFlagsOK (a b : Bits fmt) : IEEEFloat.C.MinMaxFlagsOK (f := fmt) a b {} = true := by
  unfold IEEEFloat.C.MinMaxFlagsOK; simp

/-! ## Agreement with the reference -/

/-- Off signalling NaNs, the binary operations agree with the reference. -/
theorem binBits_agree (op : BinOp) (a b : Bits fmt) :
    Agree (f := fmt) (binBits op a b) (BinOp.ref fmt op a b) := by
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

theorem binBits_isSNaN (op : BinOp) (a b : Bits fmt) : Bits.isSNaN (f := fmt) (binBits op a b) = false := by
  cases op
  · exact isSNaN_of_isNaN_isQNaN (add_isQNaN _ a b)
  · exact isSNaN_of_isNaN_isQNaN (sub_isQNaN _ a b)
  · exact isSNaN_of_isNaN_isQNaN (mul_isQNaN _ a b)
  · exact isSNaN_of_isNaN_isQNaN (div_isQNaN _ a b)
  · exact fmin_isSNaN Format.binary128_wf a b
  · exact fmax_isSNaN Format.binary128_wf a b

theorem binBits_zeroTie (op : BinOp) (a b : Bits fmt) (hz : op.zeroTie (f := fmt) a b = true) :
    binBits op a b = a ∨ binBits op a b = b := by
  have ⟨ha, hb⟩ := IEEEFloat.C.BinOp.isZero_of_zeroTie hz
  unfold BinOp.zeroTie at hz
  cases op <;> simp at hz
  · exact C.fmin_zeros ha hb
  · exact C.fmax_zeros ha hb

/-! ## The `long double` results are permitted -/

/-- **`+ - * /`, `fminl`, `fmaxl` give permitted results.** -/
theorem binBits_permitted (op : BinOp) (a b : Bits fmt) :
    BinOp.Permitted (f := fmt) op a b (binBits op a b) :=
  C.binPermitted_of_agree (binBits_isSNaN op a b) (binBits_zeroTie op a b)
    fun _ _ => binBits_agree op a b

/-- **`sqrtl`, `-x` and `fabsl` give permitted results** (`-x` and `fabsl`
exact on every operand). -/
theorem unBits_permitted (op : UnOp) (a : Bits fmt) : UnOp.Permitted (f := fmt) op a (unBits op a) := by
  refine IEEEFloat.C.UnOp.permitted_of_agree (eval := unBits) (fun op a hop => ?_)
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
theorem fmaBits_permitted (x y z : Bits fmt) :
    IEEEFloat.C.FmaPermitted (f := fmt) x y z (Spec.fma f128Policy fmt .nearestEven x y z).1 :=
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
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop :=
  BinOp.Permitted (f := fmt) op a.toBits b.toBits r.toBits
/-- `UnOp.Permitted` on `long double`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop := UnOp.Permitted (f := fmt) op a.toBits r.toBits
/-- `C.FmaPermitted` on `long double`. -/
abbrev FmaPermitted (x y z r : T) : Prop :=
  IEEEFloat.C.FmaPermitted (f := fmt) x.toBits y.toBits z.toBits r.toBits
/-- The results C permits for `(float) a`. -/
abbrev ToFloatPermitted (a : T) (r : F32) : Prop :=
  ConvertPermitted fmt Format.binary32 a.toBits r.toBits
/-- The results C permits for `(double) a`. -/
abbrev ToDoublePermitted (a : T) (r : F64) : Prop :=
  ConvertPermitted fmt Format.binary64 a.toBits r.toBits
/-- The results C permits for `(long double) f`. -/
abbrev OfFloatPermitted (a : F32) (r : T) : Prop :=
  ConvertPermitted Format.binary32 fmt a.toBits r.toBits
/-- The results C permits for `(long double) d`. -/
abbrev OfDoublePermitted (a : F64) (r : T) : Prop :=
  ConvertPermitted Format.binary64 fmt a.toBits r.toBits

-- `toBits` is a `BitVec n`, not syntactically a `Bits f`, so the generic
-- instances are named.
instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := fmt) op a.toBits b.toBits r.toBits
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := fmt) op a.toBits r.toBits
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  IEEEFloat.C.decFmaPermitted (f := fmt) x.toBits y.toBits z.toBits r.toBits
instance (a : T) (r : F32) : Decidable (ToFloatPermitted a r) :=
  IEEEFloat.C.decConvertPermitted fmt Format.binary32 a.toBits r.toBits
instance (a : T) (r : F64) : Decidable (ToDoublePermitted a r) :=
  IEEEFloat.C.decConvertPermitted fmt Format.binary64 a.toBits r.toBits
instance (a : F32) (r : T) : Decidable (OfFloatPermitted a r) :=
  IEEEFloat.C.decConvertPermitted Format.binary32 fmt a.toBits r.toBits
instance (a : F64) (r : T) : Decidable (OfDoublePermitted a r) :=
  IEEEFloat.C.decConvertPermitted Format.binary64 fmt a.toBits r.toBits

theorem binEval_permitted (op : BinOp) (a b : T) : BinPermitted op a b (binEval op a b) := by
  unfold BinPermitted; rw [toBits_binEval]; exact binBits_permitted op a.toBits b.toBits

theorem unEval_permitted (op : UnOp) (a : T) : UnPermitted op a (unEval op a) := by
  unfold UnPermitted; rw [toBits_unEval]; exact unBits_permitted op a.toBits

theorem fma_permitted (x y z : T) : FmaPermitted x y z (fma x y z) := by
  unfold FmaPermitted; rw [toBits_fma]; exact fmaBits_permitted x.toBits y.toBits z.toBits

/-- **The `long double` operations of the C view give permitted results.** -/
theorem permitted (a b c : T) (x : F32) (d : F64) :
    BinPermitted .add a b (add a b) ∧ BinPermitted .sub a b (sub a b) ∧
    BinPermitted .mul a b (mul a b) ∧ BinPermitted .div a b (div a b) ∧
    BinPermitted .fmin a b (fmin a b) ∧ BinPermitted .fmax a b (fmax a b) ∧
    UnPermitted .sqrt a (sqrt a) ∧ FmaPermitted a b c (fma a b c) ∧
    UnPermitted .neg a (neg a) ∧ UnPermitted .fabs a (fabs a) ∧
    ToFloatPermitted a (toFloat a) ∧ ToDoublePermitted a (toDouble a) ∧
    OfFloatPermitted x (ofFloat x) ∧ OfDoublePermitted d (ofDouble d) :=
  ⟨binEval_permitted .add a b, binEval_permitted .sub a b, binEval_permitted .mul a b,
   binEval_permitted .div a b, binEval_permitted .fmin a b, binEval_permitted .fmax a b,
   unEval_permitted .sqrt a, fma_permitted a b c, unEval_permitted .neg a,
   unEval_permitted .fabs a,
   convertEval_permitted Format.binary128_wf Format.binary32_wf (by decide) a.toBits,
   convertEval_permitted Format.binary128_wf Format.binary64_wf (by decide) a.toBits,
   by unfold OfFloatPermitted; rw [ofFloat_eq]
      exact convertEval_permitted Format.binary32_wf Format.binary128_wf (by decide) x.toBits,
   by unfold OfDoublePermitted; rw [ofDouble_eq]
      exact convertEval_permitted Format.binary64_wf Format.binary128_wf (by decide) d.toBits⟩

/-- **`copysignl` and the Annex F conversions to integers are permitted**:
the runtime's saturating results, a NaN by its sign, with invalid, are
among the unspecified values F.4 allows. -/
theorem annexF_permitted (a b : T) :
    CopysignPermitted (f := fmt) a.toBits b.toBits (copysign a b).toBits ∧
    ToIntPermitted (f := fmt) true 32 a.toBits (toInt32AnnexF a).1.toBitVec (toInt32AnnexF a).2 ∧
    ToIntPermitted (f := fmt) true 64 a.toBits (toInt64AnnexF a).1.toBitVec (toInt64AnnexF a).2 ∧
    ToIntPermitted (f := fmt) true 128 a.toBits (toInt128AnnexF a).1 (toInt128AnnexF a).2 ∧
    ToIntPermitted (f := fmt) false 32 a.toBits (toUInt32AnnexF a).1.toBitVec (toUInt32AnnexF a).2 ∧
    ToIntPermitted (f := fmt) false 64 a.toBits (toUInt64AnnexF a).1.toBitVec (toUInt64AnnexF a).2 ∧
    ToIntPermitted (f := fmt) false 128 a.toBits (toUInt128AnnexF a).1 (toUInt128AnnexF a).2 :=
  have p := IEEEFloat.C.toInt_permitted (f := fmt) f128Policy rfl (fun _ _ _ => ⟨rfl, rfl⟩)
  ⟨by rw [show (copysign a b).toBits = IEEEFloat.C.copysign (f := fmt) a.toBits b.toBits from
        F128.toBits_ofBits _]
      exact IEEEFloat.C.copysign_permitted (f := fmt) a.toBits b.toBits,
   p true 32 a.toBits, p true 64 a.toBits, p true 128 a.toBits,
   p false 32 a.toBits, p false 64 a.toBits, p false 128 a.toBits⟩

/-! ### Outside the contract -/

/-- `0/0` permits any quiet NaN, not a signalling one or a number. -/
example : let z := F128.ofBits 0
    BinPermitted .div z z (div z z) ∧
      ¬ BinPermitted .div z z (F128.ofBits 0x7FFF0000000000000000000000000001) ∧
      ¬ BinPermitted .div z z z := by decide +kernel

/-- `fminl(1, qNaN)` permits only `1`. -/
example : ¬ BinPermitted .fmin (F128.ofBits 0x3FFF0000000000000000000000000000)
    (F128.ofBits 0x7FFF8000000000000000000000000000)
    (F128.ofBits 0x7FFF8000000000000000000000000000) := by decide +kernel

/-- A wrapping `(int) 2^40` without invalid is not permitted. -/
example : ¬ ToIntPermitted (f := fmt) true 32 (0x40270000000000000000000000000000 : Bits fmt) 0#32 {} := by
  decide +kernel

/-! ## The payload-agnostic NaN relation

On `long double`, `NaNRel` relates the bit patterns (`a.toBits`). -/

namespace NaNRel

private theorem or_left {x y : Bool} (h : x = true) : (x || y) = true := by rw [h]; rfl
private theorem or_right {x y : Bool} (h : y = true) : (x || y) = true := by rw [h, Bool.or_true]

variable {a a' b b' c c' : T}

private theorem bin (op : BinOp)
    (hl : ∀ a b : Bits fmt, a.isNaN = true → (binBits op a b).isNaN = true)
    (hr : ∀ a b : Bits fmt, b.isNaN = true → (binBits op a b).isNaN = true)
    (ha : NaNRel (f := fmt) a.toBits a'.toBits) (hb : NaNRel (f := fmt) b.toBits b'.toBits) :
    NaNRel (f := fmt) (binEval op a b).toBits (binEval op a' b').toBits := by
  rw [toBits_binEval, toBits_binEval]
  exact IEEEFloat.C.NaNRel.map₂ (f := fmt) (binBits op) hl hr ha hb

private theorem un (op : UnOp) (h : ∀ a : Bits fmt, a.isNaN = true → (unBits op a).isNaN = true)
    (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    NaNRel (f := fmt) (unEval op a).toBits (unEval op a').toBits := by
  rw [toBits_unEval, toBits_unEval]
  exact IEEEFloat.C.NaNRel.map₁ (f := fmt) (g := fmt) (unBits op) h ha

theorem add (ha : NaNRel (f := fmt) a.toBits a'.toBits) (hb : NaNRel (f := fmt) b.toBits b'.toBits) :
    NaNRel (f := fmt) (LongDouble.add a b).toBits (LongDouble.add a' b').toBits :=
  bin .add (fun a b h => add_isNaN _ a b (or_left h)) (fun a b h => add_isNaN _ a b (or_right h)) ha hb
theorem sub (ha : NaNRel (f := fmt) a.toBits a'.toBits) (hb : NaNRel (f := fmt) b.toBits b'.toBits) :
    NaNRel (f := fmt) (LongDouble.sub a b).toBits (LongDouble.sub a' b').toBits :=
  bin .sub (fun a b h => sub_isNaN _ a b (or_left h)) (fun a b h => sub_isNaN _ a b (or_right h)) ha hb
theorem mul (ha : NaNRel (f := fmt) a.toBits a'.toBits) (hb : NaNRel (f := fmt) b.toBits b'.toBits) :
    NaNRel (f := fmt) (LongDouble.mul a b).toBits (LongDouble.mul a' b').toBits :=
  bin .mul (fun a b h => mul_isNaN _ a b (or_left h)) (fun a b h => mul_isNaN _ a b (or_right h)) ha hb
theorem div (ha : NaNRel (f := fmt) a.toBits a'.toBits) (hb : NaNRel (f := fmt) b.toBits b'.toBits) :
    NaNRel (f := fmt) (LongDouble.div a b).toBits (LongDouble.div a' b').toBits :=
  bin .div (fun a b h => div_isNaN _ a b (or_left h)) (fun a b h => div_isNaN _ a b (or_right h)) ha hb
theorem sqrt (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    NaNRel (f := fmt) (LongDouble.sqrt a).toBits (LongDouble.sqrt a').toBits :=
  un .sqrt (fun a h => sqrt_isNaN _ a h) ha
theorem fma (ha : NaNRel (f := fmt) a.toBits a'.toBits) (hb : NaNRel (f := fmt) b.toBits b'.toBits)
    (hc : NaNRel (f := fmt) c.toBits c'.toBits) :
    NaNRel (f := fmt) (LongDouble.fma a b c).toBits (LongDouble.fma a' b' c').toBits := by
  rw [toBits_fma, toBits_fma]
  exact IEEEFloat.C.NaNRel.map₃ (f := fmt)
    (fun a b c : Bits fmt => (Spec.fma f128Policy fmt .nearestEven a b c).1)
    (fun a b c h => fma_isNaN _ a b c (by rw [h]; rfl))
    (fun a b c h => fma_isNaN _ a b c (by rw [h, Bool.or_true]; rfl))
    (fun a b c h => fma_isNaN _ a b c (by rw [h, Bool.or_true]))
    ha hb hc
theorem neg (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    NaNRel (f := fmt) (LongDouble.neg a).toBits (LongDouble.neg a').toBits := by
  rw [show (LongDouble.neg a).toBits = Spec.neg fmt a.toBits from F128.toBits_ofBits _,
    show (LongDouble.neg a').toBits = Spec.neg fmt a'.toBits from F128.toBits_ofBits _]
  exact C.NaNRel.fneg ha
theorem fabs (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    NaNRel (f := fmt) (LongDouble.fabs a).toBits (LongDouble.fabs a').toBits := by
  rw [show (LongDouble.fabs a).toBits = Spec.abs fmt a.toBits from F128.toBits_ofBits _,
    show (LongDouble.fabs a').toBits = Spec.abs fmt a'.toBits from F128.toBits_ofBits _]
  exact C.NaNRel.fabs ha
theorem fmin (ha : NaNRel (f := fmt) a.toBits a'.toBits) (hb : NaNRel (f := fmt) b.toBits b'.toBits) :
    NaNRel (f := fmt) (LongDouble.fmin a b).toBits (LongDouble.fmin a' b').toBits := by
  rw [show (LongDouble.fmin a b).toBits = IEEEFloat.C.fmin (f := fmt) a.toBits b.toBits from F128.toBits_ofBits _,
    show (LongDouble.fmin a' b').toBits = IEEEFloat.C.fmin (f := fmt) a'.toBits b'.toBits from
      F128.toBits_ofBits _]
  exact C.fmin_nanRel Format.binary128_wf ha hb
theorem fmax (ha : NaNRel (f := fmt) a.toBits a'.toBits) (hb : NaNRel (f := fmt) b.toBits b'.toBits) :
    NaNRel (f := fmt) (LongDouble.fmax a b).toBits (LongDouble.fmax a' b').toBits := by
  rw [show (LongDouble.fmax a b).toBits = IEEEFloat.C.fmax (f := fmt) a.toBits b.toBits from F128.toBits_ofBits _,
    show (LongDouble.fmax a' b').toBits = IEEEFloat.C.fmax (f := fmt) a'.toBits b'.toBits from
      F128.toBits_ofBits _]
  exact C.fmax_nanRel Format.binary128_wf ha hb

/-- Conversions between formats respect `NaNRel`. -/
theorem convert {src dst : Format} (hdst : dst.WF) {x x' : Bits src} (h : NaNRel x x') :
    NaNRel (convertEval src dst x) (convertEval src dst x') :=
  IEEEFloat.C.NaNRel.map₁ (convertEval src dst) (fun a h => convert_isNaN _ hdst a h) h

/-- The comparisons do not observe NaN payloads, signs or kinds. -/
theorem cmp (ha : NaNRel (f := fmt) a.toBits a'.toBits) (hb : NaNRel (f := fmt) b.toBits b'.toBits) :
    F128.cmp a b = F128.cmp a' b' := by
  unfold F128.cmp; rw [F128.compareWith_eq false a b, F128.compareWith_eq false a' b']
  exact C.NaNRel.compare Env.default rfl false ha hb

theorem cmpPred (p : CmpPred) (ha : NaNRel (f := fmt) a.toBits a'.toBits)
    (hb : NaNRel (f := fmt) b.toBits b'.toBits) :
    LongDouble.cmpPred p a b = LongDouble.cmpPred p a' b' := by
  unfold LongDouble.cmpPred; rw [cmp ha hb]

/-- The ordinary-C conversions to integers do not observe NaNs (they are
`none` on every NaN). -/
theorem toInt32? (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    LongDouble.toInt32? a = LongDouble.toInt32? a' := by
  unfold LongDouble.toInt32? F128.toInt32?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toInt64? (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    LongDouble.toInt64? a = LongDouble.toInt64? a' := by
  unfold LongDouble.toInt64? F128.toInt64?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toInt128? (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    LongDouble.toInt128? a = LongDouble.toInt128? a' := by
  unfold LongDouble.toInt128? F128.toInt128?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toUInt32? (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    LongDouble.toUInt32? a = LongDouble.toUInt32? a' := by
  unfold LongDouble.toUInt32? F128.toUInt32?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toUInt64? (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    LongDouble.toUInt64? a = LongDouble.toUInt64? a' := by
  unfold LongDouble.toUInt64? F128.toUInt64?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]
theorem toUInt128? (ha : NaNRel (f := fmt) a.toBits a'.toBits) :
    LongDouble.toUInt128? a = LongDouble.toUInt128? a' := by
  unfold LongDouble.toUInt128? F128.toUInt128?; rw [IEEEFloat.C.NaNRel.toInt? _ _ ha]

end NaNRel

/-- **The Annex F conversions to integers do not respect `NaNRel`**: `+qNaN`
and `-qNaN` are related, but `(int) +qNaN` is `INT_MAX` and `(int) -qNaN`
is `INT_MIN`. -/
theorem nanRel_toInt32AnnexF_counterexample :
    NaNRel (f := fmt) 0x7FFF8000000000000000000000000000 0xFFFF8000000000000000000000000000 ∧
      (toInt32AnnexF (F128.ofBits 0x7FFF8000000000000000000000000000)).1 ≠
        (toInt32AnnexF (F128.ofBits 0xFFFF8000000000000000000000000000)).1 := by decide +kernel

end LongDouble
end C
end AArch64Float
