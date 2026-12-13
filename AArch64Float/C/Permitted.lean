/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C
public import AArch64Float.C.MinMax

@[expose] public section

/-!
# The A64 results are permitted C results

The core contract (`IEEEFloat.C.BinOp.Permitted` and the others,
`IEEEFloat/C/Permitted.lean`) states the results C11 Annex F permits,
relative to a target-independent reference.  This module proves that the
A64 instructions of the C view give permitted results, and states under
which FPCR settings.

The evaluation of a C operation by its A64 instruction, in an environment
`env` (`binEval`, `unEval`, `fmaEval`, `convertEval`: `fadd`, …, `fminnm`,
`fmaxnm`, `fsqrt`, `fneg`, `fabs`, `fmadd`, `fcvt`) is permitted
(`binEval_permitted`, `unEval_permitted`, `fmaEval_permitted`,
`convertEval_permitted`) when

* `env.rmode = .rn` (the reference rounds to nearest even; C's default
  rounding direction, F.8.3);
* `env.fz = false` and `env.fz16 = false` (no flushing: a flushed
  subnormal operand or result is not the IEEE result);
* for conversions, `env.ahp = false` (alternative half precision has no NaN
  or infinity encodings; `fcvt` ignores `FZ16`, so only `FZ` and `AHP`
  matter there), and the formats differ (a same-format conversion must be
  the identity, `fcvt` is unallocated for equal formats and its model
  quiets, or under `DN` replaces, a NaN);

and whatever `DN` (the default NaN is quiet, and any quiet NaN is
permitted where a NaN is expected), the trap enables (the `Spec`
evaluations ignore them; trapping is in the `…Env` API) and `UFE`
(flags only).  `fmin`/`fmax` are `fminnm`/`fmaxnm`
(`AArch64Float/C/MinMax.lean`).  The settings outside these are shown to
break the contract on concrete operands (`fz_not_permitted`,
`fz16_not_permitted`, `rmode_not_permitted`, `ahp_not_permitted`).

The `double`/`float` forms (`Double.a64_permitted`, `Single.a64_permitted`)
are at FPCR = 0, the environment of the C view; `annexF_permitted` covers
`copysign` and the saturating `fcvtzs`/`fcvtzu` conversions to integers
(`AArch64Float.fcvtzs_permitted`).
-/

namespace AArch64Float
namespace C

open IEEEFloat
open IEEEFloat.C (BinOp UnOp Agree refPolicy FmaPermitted ConvertPermitted CopysignPermitted
  ToIntPermitted QuietRel)

variable {f : Format}

/-! ## The A64 evaluation of the C operations -/

/-- The A64 result of a binary C operation in `env`: `fadd`, `fsub`,
`fmul`, `fdiv`, and `fminnm`/`fmaxnm` for `fmin`/`fmax`. -/
def binEval (env : Env) (f : Format) : BinOp → Bits f → Bits f → Bits f
  | .add, a, b => (Spec.fadd f env a b).1
  | .sub, a, b => (Spec.fsub f env a b).1
  | .mul, a, b => (Spec.fmul f env a b).1
  | .div, a, b => (Spec.fdiv f env a b).1
  | .fmin, a, b => (Spec.fminnm f env a b).1
  | .fmax, a, b => (Spec.fmaxnm f env a b).1

/-- The A64 result of a unary C operation in `env`: `fsqrt`, `fneg`, `fabs`. -/
def unEval (env : Env) (f : Format) : UnOp → Bits f → Bits f
  | .sqrt, a => (Spec.fsqrt f env a).1
  | .neg, a => Spec.fneg f a
  | .fabs, a => Spec.fabs f a

/-- The A64 result of `fma(x, y, z)` in `env`: `fmadd` with `n = x`, `m = y`,
`a = z`. -/
def fmaEval (env : Env) (f : Format) (x y z : Bits f) : Bits f := (Spec.fmadd f env x y z).1

/-- The A64 result of a conversion from `src` to `dst` in `env`: `fcvt`. -/
def convertEval (env : Env) (src dst : Format) (a : Bits src) : Bits dst :=
  (Spec.fcvt env src dst a).1

/-! ## Agreement with the reference -/

/-- The A64 policy with the reference's conversion hook.  The arithmetic
operations do not read the hook, so they compute the same as at
`aarch64Policy env`, whatever `AHP`. -/
def arithPolicy (env : Env) : Policy :=
  { aarch64Policy env with convertHook := fun _ _ _ _ => none }

/-- With `FZ` and `FZ16` clear, `arithPolicy` rounds and flushes as the
reference does. -/
theorem arithPolicy_sameRounding (env : Env) (h : env.fz = false) (h16 : env.fz16 = false) :
    (arithPolicy env).SameRounding refPolicy where
  tininess f hf := absurd (flushOutput_none env h h16 f) hf
  flushInput := funext (flushInput_none env h h16)
  flushOutput := funext (flushOutput_none env h h16)
  convertHook := rfl

theorem mode_rn {env : Env} (h : env.rmode = .rn) : env.mode = .nearestEven := by
  unfold Env.mode; rw [h]; rfl

/-- Two zeros: `fmin` is one of them. -/
theorem fmin_zeros {a b : Bits f} (ha : a.isZero = true) (hb : b.isZero = true) :
    IEEEFloat.C.fmin a b = a ∨ IEEEFloat.C.fmin a b = b := by
  obtain ⟨s, hsa⟩ := zero_of_isZero ha
  obtain ⟨t, htb⟩ := zero_of_isZero hb
  have hna := isNaN_of_decode_finite hsa
  have hnb := isNaN_of_decode_finite htb
  unfold IEEEFloat.C.fmin
  simp only [hna, hnb, ha, hb, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  rw [eq_zero_of_decode hsa, eq_zero_of_decode htb, zero_or_zero]
  cases s <;> cases t <;> simp

section
variable (hf : f.WF) (env : Env) (hrm : env.rmode = .rn) (h : env.fz = false)
  (h16 : env.fz16 = false)
include hf hrm h h16

/-- The A64 binary operations agree with the reference on operands that
are not signalling NaNs. -/
theorem binEval_agree (op : BinOp) (a b : Bits f) (hs : (a.isSNaN || b.isSNaN) = false) :
    Agree (binEval env f op a b) (BinOp.ref f op a b) := by
  have hP : (arithPolicy env).nan.Lawful := aarch64Policy_nan_lawful env
  have hR := arithPolicy_sameRounding env h h16
  have hm := mode_rn hrm
  have hfi := flushInput_none env h h16 f
  have hno := flushOutput_none env h h16 f
  simp only [Bool.or_eq_false_iff] at hs
  cases op
  · show Agree (IEEEFloat.Spec.add (aarch64Policy env) f env.mode a b).1 _
    rw [hm]
    exact IEEEFloat.C.add_agree hP hR hf .nearestEven a b (add_isNaN hf env _ a b)
  · show Agree (IEEEFloat.Spec.sub (aarch64Policy env) f env.mode a b).1 _
    rw [hm]
    exact IEEEFloat.C.sub_agree hP hR hf .nearestEven a b (sub_isNaN hf env _ a b)
  · show Agree (IEEEFloat.Spec.mul (aarch64Policy env) f env.mode a b).1 _
    rw [hm]
    exact IEEEFloat.C.mul_agree hP hR hf .nearestEven a b (mul_isNaN hf env _ a b)
  · show Agree (IEEEFloat.Spec.div (aarch64Policy env) f env.mode a b).1 _
    rw [hm]
    exact IEEEFloat.C.div_agree hP hR hf .nearestEven a b (div_isNaN hf env _ a b)
  · exact fminnm_agree hf env hfi hno hs.1 hs.2
  · exact fmaxnm_agree hf env hfi hno hs.1 hs.2

theorem unEval_agree (op : UnOp) (a : Bits f) : Agree (unEval env f op a) (UnOp.ref f op a) := by
  have hP : (arithPolicy env).nan.Lawful := aarch64Policy_nan_lawful env
  have hR := arithPolicy_sameRounding env h h16
  cases op
  · show Agree (IEEEFloat.Spec.sqrt (aarch64Policy env) f env.mode a).1 _
    rw [mode_rn hrm]
    exact IEEEFloat.C.sqrt_agree hP hR hf .nearestEven a (sqrt_isNaN hf env _ a)
  · exact Agree.refl _
  · exact Agree.refl _

theorem fmaEval_agree (x y z : Bits f) : Agree (fmaEval env f x y z) (IEEEFloat.C.fmaRef f x y z) := by
  have hP : (arithPolicy env).nan.Lawful := aarch64Policy_nan_lawful env
  have hR := arithPolicy_sameRounding env h h16
  show Agree (IEEEFloat.Spec.fma (aarch64Policy env) f env.mode x y z).1 _
  rw [mode_rn hrm]
  exact IEEEFloat.C.fma_agree hP hR hf .nearestEven x y z (fma_isNaN hf env _ x y z)

end

/-- No binary A64 operation of the C view returns a signalling NaN, in any
environment. -/
theorem binEval_isSNaN (hf : f.WF) (env : Env) (op : BinOp) (a b : Bits f) :
    (binEval env f op a b).isSNaN = false := by
  cases op
  · exact add_isSNaN hf env _ a b
  · exact sub_isSNaN hf env _ a b
  · exact mul_isSNaN hf env _ a b
  · exact div_isSNaN hf env _ a b
  · exact minMaxNum_isSNaN hf env false a b
  · exact minMaxNum_isSNaN hf env true a b

/-! ## The A64 results are permitted -/

section
variable (hf : f.WF) (env : Env) (hrm : env.rmode = .rn) (h : env.fz = false)
  (h16 : env.fz16 = false)
include hf hrm h h16

/-- With round to nearest even and no flushing, whatever `DN`, the A64
binary operations give permitted results. -/
theorem binEval_permitted (op : BinOp) (a b : Bits f) :
    (BinOp.Permitted op) a b (binEval env f op a b) := by
  have hfi := flushInput_none env h h16 f
  have hno := flushOutput_none env h h16 f
  refine IEEEFloat.C.BinOp.permitted_of_agree (binEval_isSNaN hf env) (fun op a b hz => ?_)
    (fun op a b hs _ => binEval_agree hf env hrm h h16 op a b hs) op a b
  have ⟨ha, hb⟩ := IEEEFloat.C.BinOp.isZero_of_zeroTie hz
  obtain ⟨s, hsa⟩ := zero_of_isZero ha
  obtain ⟨t, htb⟩ := zero_of_isZero hb
  have hna := isNaN_of_decode_finite hsa
  have hnb := isNaN_of_decode_finite htb
  have hsa' := isSNaN_false_of_isNaN_false hna
  have hsb' := isSNaN_false_of_isNaN_false hnb
  have hn : (a.isNaN && b.isNaN) = false := by rw [hna]; rfl
  unfold BinOp.zeroTie at hz
  cases op <;> simp at hz
  · show (Spec.fminnm f env a b).1 = a ∨ (Spec.fminnm f env a b).1 = b
    rw [fminnm_fst_of_not_nan hf env hfi hno hsa' hsb' hn]
    exact fmin_zeros ha hb
  · show (Spec.fmaxnm f env a b).1 = a ∨ (Spec.fmaxnm f env a b).1 = b
    rw [fmaxnm_fst_of_not_nan hf env hfi hno hsa' hsb' hn]
    unfold IEEEFloat.C.fmax
    simp only [hna, hnb, ha, hb, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    rw [eq_zero_of_decode hsa, eq_zero_of_decode htb, zero_and_zero]
    cases s <;> cases t <;> simp

/-- With round to nearest even and no flushing, whatever `DN`, `fsqrt`,
`fneg` and `fabs` give permitted results. -/
theorem unEval_permitted (op : UnOp) (a : Bits f) : (UnOp.Permitted op) a (unEval env f op a) := by
  refine IEEEFloat.C.UnOp.permitted_of_agree (fun op a hop => ?_) (fun op a hop _ => ?_)
    (fun op a _ _ => unEval_agree hf env hrm h h16 op a) op a
  · cases op
    · exact sqrt_isSNaN hf env _ a
    · cases hop
    · cases hop
  · cases op
    · cases hop
    · rfl
    · rfl

/-- With round to nearest even and no flushing, whatever `DN`, `fmadd`
gives permitted `fma` results. -/
theorem fmaEval_permitted (x y z : Bits f) : FmaPermitted x y z (fmaEval env f x y z) :=
  IEEEFloat.C.fmaPermitted_of_agree (fma_isSNaN hf env _ x y z)
    fun _ => fmaEval_agree hf env hrm h h16 x y z

end

/-- With round to nearest even, `FZ` and `AHP` clear, whatever `FZ16` and
`DN`, `fcvt` between different formats gives a permitted conversion result. -/
theorem convertEval_permitted {src dst : Format} (hsrc : src.WF) (hdst : dst.WF) (hne : src ≠ dst)
    (env : Env) (hrm : env.rmode = .rn) (h : env.fz = false) (hahp : env.ahp = false)
    (a : Bits src) : ConvertPermitted src dst a (convertEval env src dst a) := by
  have hR := aarch64Policy_sameRounding { env with fz16 := false } h rfl hahp
  have hm := mode_rn hrm
  refine IEEEFloat.C.convertPermitted_of_agree ?_ (fun e _ => absurd e hne) (fun _ _ => ?_)
  · exact convert_isSNaN hdst { env with fz16 := false } hahp _ a
  · show Agree (IEEEFloat.Spec.convert (fcvtPolicy env) env.mode src dst a).1 _
    rw [hm]
    exact IEEEFloat.C.convert_agree hR hsrc hdst .nearestEven a
      (convert_isNaN hdst { env with fz16 := false } hahp _ a)

/-! ## Outside the conditions -/

/-- `FZ = 1`: `fadd` of the smallest positive binary64 subnormal and `+0`
is `+0` (the operand is flushed), not the subnormal C requires. -/
theorem fz_not_permitted :
    ¬ (BinOp.Permitted .add) (1 : Bits Format.binary64) 0
      (binEval { fz := true } Format.binary64 .add 1 0) := by decide +kernel

/-- `FZ16 = 1`: the same for binary16. -/
theorem fz16_not_permitted :
    ¬ (BinOp.Permitted .add) (1 : Bits Format.binary16) 0
      (binEval { fz16 := true } Format.binary16 .add 1 0) := by decide +kernel

/-- `RMode = RP`: `1 + 2⁻²⁴` in binary32 rounds up to `1 + 2⁻²³`, not to
nearest even (`1`). -/
theorem rmode_not_permitted :
    ¬ (BinOp.Permitted .add) (0x3F800000 : Bits Format.binary32) 0x33800000
      (binEval { rmode := .rp } Format.binary32 .add 0x3F800000 0x33800000) := by decide +kernel

/-- `AHP = 1`: converting a binary32 quiet NaN to binary16 gives `+0`
(alternative half precision has no NaN), not a NaN. -/
theorem ahp_not_permitted :
    ¬ ConvertPermitted Format.binary32 Format.binary16 (0x7FC00000 : Bits Format.binary32)
      (convertEval { ahp := true } Format.binary32 Format.binary16 0x7FC00000) := by
  decide +kernel

/-- `DN = 1` is permitted: `0 · ∞ + qNaN` (`fmadd`) gives the default NaN
rather than the quiet NaN operand, a quiet NaN as C requires. -/
example : FmaPermitted (0 : Bits Format.binary64) 0x7FF0000000000000 0x7FF8000000000001
    (fmaEval { dn := true } Format.binary64 0 0x7FF0000000000000 0x7FF8000000000001) :=
  fmaEval_permitted Format.binary64_wf _ rfl rfl rfl _ _ _

/-! ## `double` -/

namespace Double

/-- `BinOp.Permitted` on `double`. -/
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop :=
  BinOp.Permitted (f := Format.binary64) op a b r
/-- `UnOp.Permitted` on `double`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop := UnOp.Permitted (f := Format.binary64) op a r
/-- `C.FmaPermitted` on `double`. -/
abbrev FmaPermitted (x y z r : T) : Prop := IEEEFloat.C.FmaPermitted (f := Format.binary64) x y z r
/-- The results C permits for `(float)a`. -/
abbrev ToFloatPermitted (a : T) (r : Single.T) : Prop :=
  ConvertPermitted Format.binary64 Format.binary32 a r

-- `T` is `BitVec n`, not syntactically `Bits f`, so the generic instances
-- are not found by unification at instance transparency; these apply them.
instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := Format.binary64) op a b r
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := Format.binary64) op a r
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  IEEEFloat.C.decFmaPermitted (f := Format.binary64) x y z r
instance (a : T) (r : BitVec 32) : Decidable (ToFloatPermitted a r) :=
  IEEEFloat.C.decConvertPermitted Format.binary64 Format.binary32 a r

/-- The C `double` view is the evaluation at FPCR = 0. -/
theorem eval_add (a b : T) : binEval Env.default Format.binary64 .add a b = add a b := rfl
theorem eval_sub (a b : T) : binEval Env.default Format.binary64 .sub a b = sub a b := rfl
theorem eval_mul (a b : T) : binEval Env.default Format.binary64 .mul a b = mul a b := rfl
theorem eval_div (a b : T) : binEval Env.default Format.binary64 .div a b = div a b := rfl
theorem eval_fmin (a b : T) : binEval Env.default Format.binary64 .fmin a b = fmin a b := rfl
theorem eval_fmax (a b : T) : binEval Env.default Format.binary64 .fmax a b = fmax a b := rfl
theorem eval_sqrt (a : T) : unEval Env.default Format.binary64 .sqrt a = sqrt a := rfl
theorem eval_neg (a : T) : unEval Env.default Format.binary64 .neg a = neg a := rfl
theorem eval_fabs (a : T) : unEval Env.default Format.binary64 .fabs a = fabs a := rfl
theorem eval_fma (x y z : T) : fmaEval Env.default Format.binary64 x y z = fma x y z := rfl
theorem eval_toFloat (a : T) :
    convertEval Env.default Format.binary64 Format.binary32 a = toFloat a := rfl

/-- The C `double` operations of the A64 view (`fadd`, `fsub`, `fmul`,
`fdiv`, `fminnm`, `fmaxnm`, `fsqrt`, `fmadd`, `fneg`, `fabs`, `fcvt` at
FPCR = 0) give permitted results. -/
theorem a64_permitted (a b c : T) :
    BinPermitted .add a b (add a b) ∧ BinPermitted .sub a b (sub a b) ∧
    BinPermitted .mul a b (mul a b) ∧ BinPermitted .div a b (div a b) ∧
    BinPermitted .fmin a b (fmin a b) ∧ BinPermitted .fmax a b (fmax a b) ∧
    UnPermitted .sqrt a (sqrt a) ∧ FmaPermitted a b c (fma a b c) ∧
    UnPermitted .neg a (neg a) ∧ UnPermitted .fabs a (fabs a) ∧
    ToFloatPermitted a (toFloat a) :=
  have hf := Format.binary64_wf
  have p := binEval_permitted hf Env.default rfl rfl rfl
  have u := unEval_permitted hf Env.default rfl rfl rfl
  ⟨p .add a b, p .sub a b, p .mul a b, p .div a b, p .fmin a b, p .fmax a b, u .sqrt a,
   fmaEval_permitted hf Env.default rfl rfl rfl a b c, u .neg a, u .fabs a,
   convertEval_permitted Format.binary64_wf Format.binary32_wf (by decide) Env.default rfl rfl rfl
     a⟩

/-- `copysign` and the Annex F conversions to integers (`fcvtzs`/`fcvtzu`,
saturating, invalid when out of range) are permitted. -/
theorem annexF_permitted (a b : T) :
    CopysignPermitted (f := Format.binary64) a b (copysign a b) ∧
    ToIntPermitted (f := Format.binary64) true 32 a (toInt32AnnexF a).1 (toInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary64) true 64 a (toInt64AnnexF a).1 (toInt64AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary64) false 32 a (toUInt32AnnexF a).1 (toUInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary64) false 64 a (toUInt64AnnexF a).1 (toUInt64AnnexF a).2 :=
  ⟨IEEEFloat.C.copysign_permitted (f := Format.binary64) a b,
   fcvtzs_permitted (f := Format.binary64) Env.default rfl rfl 32 a, fcvtzs_permitted (f := Format.binary64) Env.default rfl rfl 64 a,
   fcvtzu_permitted (f := Format.binary64) Env.default rfl rfl 32 a, fcvtzu_permitted (f := Format.binary64) Env.default rfl rfl 64 a⟩

end Double

/-! ## `float` -/

namespace Single

/-- `BinOp.Permitted` on `float`. -/
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop :=
  BinOp.Permitted (f := Format.binary32) op a b r
/-- `UnOp.Permitted` on `float`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop := UnOp.Permitted (f := Format.binary32) op a r
/-- `C.FmaPermitted` on `float`. -/
abbrev FmaPermitted (x y z r : T) : Prop := IEEEFloat.C.FmaPermitted (f := Format.binary32) x y z r
/-- The results C permits for `(double)a`. -/
abbrev ToDoublePermitted (a : T) (r : Double.T) : Prop :=
  ConvertPermitted Format.binary32 Format.binary64 a r

instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := Format.binary32) op a b r
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := Format.binary32) op a r
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  IEEEFloat.C.decFmaPermitted (f := Format.binary32) x y z r
instance (a : T) (r : BitVec 64) : Decidable (ToDoublePermitted a r) :=
  IEEEFloat.C.decConvertPermitted Format.binary32 Format.binary64 a r

theorem eval_add (a b : T) : binEval Env.default Format.binary32 .add a b = add a b := rfl
theorem eval_sub (a b : T) : binEval Env.default Format.binary32 .sub a b = sub a b := rfl
theorem eval_mul (a b : T) : binEval Env.default Format.binary32 .mul a b = mul a b := rfl
theorem eval_div (a b : T) : binEval Env.default Format.binary32 .div a b = div a b := rfl
theorem eval_fmin (a b : T) : binEval Env.default Format.binary32 .fmin a b = fmin a b := rfl
theorem eval_fmax (a b : T) : binEval Env.default Format.binary32 .fmax a b = fmax a b := rfl
theorem eval_sqrt (a : T) : unEval Env.default Format.binary32 .sqrt a = sqrt a := rfl
theorem eval_neg (a : T) : unEval Env.default Format.binary32 .neg a = neg a := rfl
theorem eval_fabs (a : T) : unEval Env.default Format.binary32 .fabs a = fabs a := rfl
theorem eval_fma (x y z : T) : fmaEval Env.default Format.binary32 x y z = fma x y z := rfl
theorem eval_toDouble (a : T) :
    convertEval Env.default Format.binary32 Format.binary64 a = toDouble a := rfl

/-- The C `float` operations of the A64 view give permitted results. -/
theorem a64_permitted (a b c : T) :
    BinPermitted .add a b (add a b) ∧ BinPermitted .sub a b (sub a b) ∧
    BinPermitted .mul a b (mul a b) ∧ BinPermitted .div a b (div a b) ∧
    BinPermitted .fmin a b (fmin a b) ∧ BinPermitted .fmax a b (fmax a b) ∧
    UnPermitted .sqrt a (sqrt a) ∧ FmaPermitted a b c (fma a b c) ∧
    UnPermitted .neg a (neg a) ∧ UnPermitted .fabs a (fabs a) ∧
    ToDoublePermitted a (toDouble a) :=
  have hf := Format.binary32_wf
  have p := binEval_permitted hf Env.default rfl rfl rfl
  have u := unEval_permitted hf Env.default rfl rfl rfl
  ⟨p .add a b, p .sub a b, p .mul a b, p .div a b, p .fmin a b, p .fmax a b, u .sqrt a,
   fmaEval_permitted hf Env.default rfl rfl rfl a b c, u .neg a, u .fabs a,
   convertEval_permitted Format.binary32_wf Format.binary64_wf (by decide) Env.default rfl rfl rfl
     a⟩

/-- `copysign` and the Annex F conversions to integers are permitted. -/
theorem annexF_permitted (a b : T) :
    CopysignPermitted (f := Format.binary32) a b (copysign a b) ∧
    ToIntPermitted (f := Format.binary32) true 32 a (toInt32AnnexF a).1 (toInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary32) true 64 a (toInt64AnnexF a).1 (toInt64AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary32) false 32 a (toUInt32AnnexF a).1 (toUInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary32) false 64 a (toUInt64AnnexF a).1 (toUInt64AnnexF a).2 :=
  ⟨IEEEFloat.C.copysign_permitted (f := Format.binary32) a b,
   fcvtzs_permitted (f := Format.binary32) Env.default rfl rfl 32 a, fcvtzs_permitted (f := Format.binary32) Env.default rfl rfl 64 a,
   fcvtzu_permitted (f := Format.binary32) Env.default rfl rfl 32 a, fcvtzu_permitted (f := Format.binary32) Env.default rfl rfl 64 a⟩

end Single

end C
end AArch64Float
