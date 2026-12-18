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
`fmaxnm`, `fsqrt`, `fneg`, `fabs`, `fmadd`, `fcvt`) is permitted under the
FPCR controls that operation reads:

* `fneg`, `fabs`: always (`fneg_permitted`, `fabs_permitted`);
* `fminnm`, `fmaxnm`: no flushing in the format (`NoFlush env f`: `FZ16`
  clear for half, `FZ` clear otherwise), in every rounding mode
  (`fminnm_permitted`, `fmaxnm_permitted`);
* `fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `fmadd`: `env.rmode = .rn` (the
  reference rounds to nearest even; C's default rounding direction, F.8.3)
  and `NoFlush env f` (a flushed subnormal operand or result is not the
  IEEE result) (`binEval_permitted`, `unEval_permitted`,
  `fmaEval_permitted`);
* `fcvt` between different formats: `env.rmode = .rn`, `env.fz = false`
  (`fcvt` ignores `FZ16`) and `env.ahp = false` (alternative half
  precision has no NaN or infinity encodings) (`convertEval_permitted`);
  between binary32 and binary64 `AHP` is not read
  (`convertEval_permitted_of_ne_half`), and binary32 to binary64 is exact,
  so in every rounding mode (`convertEval_permitted_widen`).  A
  same-format conversion is excluded: it must be the identity, `fcvt` is
  unallocated for equal formats and its model quiets, or under `DN`
  replaces, a NaN;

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
open IEEEFloat.C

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

/-! ## No flushing in a format -/

/-- No flushing in format `f`: `FZ16` clear for half precision, `FZ` clear
for every other format (the control `FPUnpackBase`/`FPRoundBase` read for
`f`). -/
def NoFlush (env : Env) (f : Format) : Prop :=
  if f = Format.binary16 then env.fz16 = false else env.fz = false

instance (env : Env) (f : Format) : Decidable (NoFlush env f) := by
  unfold NoFlush; infer_instance

theorem NoFlush.flushInput {env : Env} (h : NoFlush env f) :
    (aarch64Policy env).flushInput f = none := by
  unfold NoFlush at h
  show AArch64Float.flushInput env f = none
  unfold AArch64Float.flushInput
  split <;> simp_all

theorem NoFlush.flushOutput {env : Env} (h : NoFlush env f) :
    (aarch64Policy env).flushOutput f = none := by
  unfold NoFlush at h
  show AArch64Float.flushOutput env f = none
  unfold AArch64Float.flushOutput
  split <;> simp_all

theorem noFlush_of {env : Env} (h : env.fz = false) (h16 : env.fz16 = false) : NoFlush env f := by
  unfold NoFlush; split <;> assumption

/-- binary64 is flushed only under `FZ`. -/
theorem noFlush_binary64 {env : Env} (h : env.fz = false) : NoFlush env Format.binary64 := by
  unfold NoFlush; split
  · next hc => exact absurd hc (by decide)
  · exact h

/-- binary32 is flushed only under `FZ`. -/
theorem noFlush_binary32 {env : Env} (h : env.fz = false) : NoFlush env Format.binary32 := by
  unfold NoFlush; split
  · next hc => exact absurd hc (by decide)
  · exact h

/-- binary16 is flushed only under `FZ16`. -/
theorem noFlush_binary16 {env : Env} (h16 : env.fz16 = false) : NoFlush env Format.binary16 := by
  unfold NoFlush; simp [h16]

/-! ## Agreement with the reference -/

/-- The A64 policy without flushing and with the reference's conversion
hook: in a format `f` where `env` does not flush (`NoFlush env f`), the
arithmetic operations compute the same as at `aarch64Policy env`
(`add_arithPolicy` and the others). -/
def arithPolicy (env : Env) : Policy :=
  { aarch64Policy env with
    flushInput := fun _ => none
    flushOutput := fun _ => none
    convertHook := fun _ _ _ _ => none }

/-- `arithPolicy` rounds and flushes as the reference does. -/
theorem arithPolicy_sameRounding (env : Env) : (arithPolicy env).SameRounding refPolicy :=
  ⟨fun _ h => absurd rfl h, rfl, rfl, rfl⟩

section
variable {env : Env} (h : NoFlush env f) (rm : RoundingMode)
include h

theorem add_arithPolicy (a b : Bits f) :
    IEEEFloat.Spec.add (aarch64Policy env) f rm a b = IEEEFloat.Spec.add (arithPolicy env) f rm a b := by
  unfold IEEEFloat.Spec.add Policy.unpack2 Policy.finite Policy.roundBits Policy.round
  simp only [h.flushInput, h.flushOutput]; rfl

theorem sub_arithPolicy (a b : Bits f) :
    IEEEFloat.Spec.sub (aarch64Policy env) f rm a b = IEEEFloat.Spec.sub (arithPolicy env) f rm a b := by
  unfold IEEEFloat.Spec.sub Policy.unpack2 Policy.finite Policy.roundBits Policy.round
  simp only [h.flushInput, h.flushOutput]; rfl

theorem mul_arithPolicy (a b : Bits f) :
    IEEEFloat.Spec.mul (aarch64Policy env) f rm a b = IEEEFloat.Spec.mul (arithPolicy env) f rm a b := by
  unfold IEEEFloat.Spec.mul Policy.unpack2 Policy.finite Policy.roundBits Policy.round
  simp only [h.flushInput, h.flushOutput]; rfl

theorem div_arithPolicy (a b : Bits f) :
    IEEEFloat.Spec.div (aarch64Policy env) f rm a b = IEEEFloat.Spec.div (arithPolicy env) f rm a b := by
  unfold IEEEFloat.Spec.div Policy.unpack2 Policy.finite Policy.roundBits Policy.round
  simp only [h.flushInput, h.flushOutput]; rfl

theorem sqrt_arithPolicy (a : Bits f) :
    IEEEFloat.Spec.sqrt (aarch64Policy env) f rm a = IEEEFloat.Spec.sqrt (arithPolicy env) f rm a := by
  unfold IEEEFloat.Spec.sqrt Policy.unpack1 IEEEFloat.Spec.sqrtPosP
  simp only [h.flushInput, h.flushOutput]; rfl

theorem fma_arithPolicy (x y z : Bits f) :
    IEEEFloat.Spec.fma (aarch64Policy env) f rm x y z =
      IEEEFloat.Spec.fma (arithPolicy env) f rm x y z := by
  unfold IEEEFloat.Spec.fma Policy.unpack3 Policy.finite Policy.roundBits Policy.round
  simp only [h.flushInput, h.flushOutput]; rfl

end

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

/-- Two zeros: `fmax` is one of them. -/
theorem fmax_zeros {a b : Bits f} (ha : a.isZero = true) (hb : b.isZero = true) :
    IEEEFloat.C.fmax a b = a ∨ IEEEFloat.C.fmax a b = b := by
  obtain ⟨s, hsa⟩ := zero_of_isZero ha
  obtain ⟨t, htb⟩ := zero_of_isZero hb
  have hna := isNaN_of_decode_finite hsa
  have hnb := isNaN_of_decode_finite htb
  unfold IEEEFloat.C.fmax
  simp only [hna, hnb, ha, hb, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  rw [eq_zero_of_decode hsa, eq_zero_of_decode htb, zero_and_zero]
  cases s <;> cases t <;> simp

section
variable (hf : f.WF) (env : Env) (hrm : env.rmode = .rn) (h : NoFlush env f)
include hf hrm h

/-- With round to nearest even and no flushing in `f`, the A64 binary
operations agree with the reference on operands that are not signalling
NaNs. -/
theorem binEval_agree (op : BinOp) (a b : Bits f) (hs : (a.isSNaN || b.isSNaN) = false) :
    Agree (binEval env f op a b) (BinOp.ref f op a b) := by
  have hP : (arithPolicy env).nan.Lawful := aarch64Policy_nan_lawful env
  have hR := arithPolicy_sameRounding env
  have hm := mode_rn hrm
  simp only [Bool.or_eq_false_iff] at hs
  cases op
  · show Agree (IEEEFloat.Spec.add (aarch64Policy env) f env.mode a b).1 _
    rw [hm, add_arithPolicy h]
    exact IEEEFloat.C.add_agree hP hR hf .nearestEven a b
      (by rw [← add_arithPolicy h]; exact add_isNaN hf env _ a b)
  · show Agree (IEEEFloat.Spec.sub (aarch64Policy env) f env.mode a b).1 _
    rw [hm, sub_arithPolicy h]
    exact IEEEFloat.C.sub_agree hP hR hf .nearestEven a b
      (by rw [← sub_arithPolicy h]; exact sub_isNaN hf env _ a b)
  · show Agree (IEEEFloat.Spec.mul (aarch64Policy env) f env.mode a b).1 _
    rw [hm, mul_arithPolicy h]
    exact IEEEFloat.C.mul_agree hP hR hf .nearestEven a b
      (by rw [← mul_arithPolicy h]; exact mul_isNaN hf env _ a b)
  · show Agree (IEEEFloat.Spec.div (aarch64Policy env) f env.mode a b).1 _
    rw [hm, div_arithPolicy h]
    exact IEEEFloat.C.div_agree hP hR hf .nearestEven a b
      (by rw [← div_arithPolicy h]; exact div_isNaN hf env _ a b)
  · exact fminnm_agree hf env h.flushInput h.flushOutput hs.1 hs.2
  · exact fmaxnm_agree hf env h.flushInput h.flushOutput hs.1 hs.2

/-- With round to nearest even and no flushing in `f`, `fsqrt` agrees with
the reference (`fneg` and `fabs` in any environment). -/
theorem unEval_agree (op : UnOp) (a : Bits f) : Agree (unEval env f op a) (UnOp.ref f op a) := by
  have hP : (arithPolicy env).nan.Lawful := aarch64Policy_nan_lawful env
  have hR := arithPolicy_sameRounding env
  cases op
  · show Agree (IEEEFloat.Spec.sqrt (aarch64Policy env) f env.mode a).1 _
    rw [mode_rn hrm, sqrt_arithPolicy h]
    exact IEEEFloat.C.sqrt_agree hP hR hf .nearestEven a
      (by rw [← sqrt_arithPolicy h]; exact sqrt_isNaN hf env _ a)
  · exact Agree.refl _
  · exact Agree.refl _

theorem fmaEval_agree (x y z : Bits f) : Agree (fmaEval env f x y z) (IEEEFloat.C.fmaRef f x y z) := by
  have hP : (arithPolicy env).nan.Lawful := aarch64Policy_nan_lawful env
  have hR := arithPolicy_sameRounding env
  show Agree (IEEEFloat.Spec.fma (aarch64Policy env) f env.mode x y z).1 _
  rw [mode_rn hrm, fma_arithPolicy h]
  exact IEEEFloat.C.fma_agree hP hR hf .nearestEven x y z
    (by rw [← fma_arithPolicy h]; exact fma_isNaN hf env _ x y z)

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

/-- With no flushing in `f`, in any rounding mode, `fminnm`/`fmaxnm` of two
zeros of opposite signs return one of them. -/
theorem binEval_zeroTie (hf : f.WF) (env : Env) (h : NoFlush env f) (op : BinOp) (a b : Bits f)
    (hz : op.zeroTie a b = true) : binEval env f op a b = a ∨ binEval env f op a b = b := by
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
    rw [fminnm_fst_of_not_nan hf env h.flushInput h.flushOutput hsa' hsb' hn]
    exact fmin_zeros ha hb
  · show (Spec.fmaxnm f env a b).1 = a ∨ (Spec.fmaxnm f env a b).1 = b
    rw [fmaxnm_fst_of_not_nan hf env h.flushInput h.flushOutput hsa' hsb' hn]
    exact fmax_zeros ha hb

/-! ## The A64 results are permitted -/

/-- `BinOp.permitted_of_agree` for a single operation. -/
theorem binPermitted_of_agree {op : BinOp} {a b r : Bits f} (hs : r.isSNaN = false)
    (hz : op.zeroTie a b = true → r = a ∨ r = b)
    (ha : (a.isSNaN || b.isSNaN) = false → op.zeroTie a b = false → Agree r (BinOp.ref f op a b)) :
    BinOp.Permitted op a b r := by
  unfold BinOp.Permitted BinOp.PermittedBy
  split
  · trivial
  rename_i h1
  split
  · exact hz ‹_›
  rename_i h2
  exact IEEEFloat.C.QuietRel.of_agree' (IEEEFloat.C.QuietRel.of_not_isSNaN hs)
    (ha (by simpa using h1) (by simpa using h2))

/-- With round to nearest even and no flushing in `f`, whatever `DN`, the
A64 binary operations give permitted results. -/
theorem binEval_permitted (hf : f.WF) (env : Env) (hrm : env.rmode = .rn) (h : NoFlush env f)
    (op : BinOp) (a b : Bits f) : (BinOp.Permitted op) a b (binEval env f op a b) :=
  binPermitted_of_agree (binEval_isSNaN hf env op a b) (binEval_zeroTie hf env h op a b)
    fun hs _ => binEval_agree hf env hrm h op a b hs

/-- With no flushing in `f`, in any rounding mode, whatever `DN`, `fminnm`
gives permitted `fmin` results. -/
theorem fminnm_permitted (hf : f.WF) (env : Env) (h : NoFlush env f) (a b : Bits f) :
    (BinOp.Permitted .fmin) a b (binEval env f .fmin a b) := by
  refine binPermitted_of_agree (binEval_isSNaN hf env .fmin a b)
    (binEval_zeroTie hf env h .fmin a b) fun hs _ => ?_
  simp only [Bool.or_eq_false_iff] at hs
  exact fminnm_agree hf env h.flushInput h.flushOutput hs.1 hs.2

/-- With no flushing in `f`, in any rounding mode, whatever `DN`, `fmaxnm`
gives permitted `fmax` results. -/
theorem fmaxnm_permitted (hf : f.WF) (env : Env) (h : NoFlush env f) (a b : Bits f) :
    (BinOp.Permitted .fmax) a b (binEval env f .fmax a b) := by
  refine binPermitted_of_agree (binEval_isSNaN hf env .fmax a b)
    (binEval_zeroTie hf env h .fmax a b) fun hs _ => ?_
  simp only [Bool.or_eq_false_iff] at hs
  exact fmaxnm_agree hf env h.flushInput h.flushOutput hs.1 hs.2

/-- With round to nearest even and no flushing in `f`, whatever `DN`,
`fsqrt`, `fneg` and `fabs` give permitted results. -/
theorem unEval_permitted (hf : f.WF) (env : Env) (hrm : env.rmode = .rn) (h : NoFlush env f)
    (op : UnOp) (a : Bits f) : (UnOp.Permitted op) a (unEval env f op a) := by
  refine IEEEFloat.C.UnOp.permitted_of_agree (fun op a hop => ?_) (fun op a hop => ?_)
    (fun op a _ _ => unEval_agree hf env hrm h op a) op a
  · cases op
    · exact sqrt_isSNaN hf env _ a
    · cases hop
    · cases hop
  · cases op
    · cases hop
    · rfl
    · rfl

/-- `fneg` gives permitted `-x` results in every environment (it reads no
FPCR control). -/
theorem fneg_permitted (env : Env) (a : Bits f) : (UnOp.Permitted .neg) a (unEval env f .neg a) := by
  unfold UnOp.Permitted UnOp.PermittedBy
  simp only [UnOp.isExact, ↓reduceIte]; rfl

/-- `fabs` gives permitted `fabs` results in every environment. -/
theorem fabs_permitted (env : Env) (a : Bits f) : (UnOp.Permitted .fabs) a (unEval env f .fabs a) := by
  unfold UnOp.Permitted UnOp.PermittedBy
  simp only [UnOp.isExact, ↓reduceIte]; rfl

/-- With round to nearest even and no flushing in `f`, whatever `DN`,
`fmadd` gives permitted `fma` results. -/
theorem fmaEval_permitted (hf : f.WF) (env : Env) (hrm : env.rmode = .rn) (h : NoFlush env f)
    (x y z : Bits f) : FmaPermitted x y z (fmaEval env f x y z) :=
  IEEEFloat.C.fmaPermitted_of_agree (fma_isSNaN hf env _ x y z)
    fun _ => fmaEval_agree hf env hrm h x y z

/-! ### Conversions -/

/-- With round to nearest even, `FZ` and `AHP` clear, whatever `FZ16` and
`DN`, `fcvt` between different formats gives a permitted conversion result.
(`fcvt` ignores `FZ16`; of two different formats at least one is not half,
so `FZ` is read.) -/
theorem convertEval_permitted {src dst : Format} (hsrc : src.WF) (hdst : dst.WF) (hne : src ≠ dst)
    (env : Env) (hrm : env.rmode = .rn) (h : env.fz = false) (hahp : env.ahp = false)
    (a : Bits src) : ConvertPermitted src dst a (convertEval env src dst a) := by
  have hR := aarch64Policy_sameRounding { env with fz16 := false } h rfl hahp
  have hm := mode_rn hrm
  refine IEEEFloat.C.convertPermitted_of_agree ?_ (fun e => absurd e hne) (fun _ _ => ?_)
  · exact fun _ _ => convert_isSNaN hdst { env with fz16 := false } hahp _ a
  · show Agree (IEEEFloat.Spec.convert (fcvtPolicy env) env.mode src dst a).1 _
    rw [hm]
    exact IEEEFloat.C.convert_agree hR hsrc hdst .nearestEven a
      (convert_isNaN hdst { env with fz16 := false } hahp _ a)

/-- Between formats other than half precision, `fcvt` does not read `AHP`. -/
theorem fcvt_ahp {src dst : Format} (hs : src ≠ Format.binary16) (hd : dst ≠ Format.binary16)
    (env : Env) (a : Bits src) :
    Spec.fcvt env src dst a = Spec.fcvt { env with ahp := false } src dst a := by
  have h1 : (fcvtPolicy env).convertHook env.mode src dst a = none := by
    simp [fcvtPolicy, aarch64Policy, ahpHook, hs, hd]
  have h2 : (fcvtPolicy { env with ahp := false }).convertHook env.mode src dst a = none := by
    simp [fcvtPolicy, aarch64Policy]
  show IEEEFloat.Spec.convert (fcvtPolicy env) env.mode src dst a =
    IEEEFloat.Spec.convert (fcvtPolicy { env with ahp := false }) env.mode src dst a
  unfold IEEEFloat.Spec.convert
  rw [h1, h2]
  rfl

/-- Between formats other than half precision (binary32 and binary64), with
round to nearest even and `FZ` clear, whatever `AHP`, `FZ16` and `DN`,
`fcvt` gives a permitted conversion result. -/
theorem convertEval_permitted_of_ne_half {src dst : Format} (hsrc : src.WF) (hdst : dst.WF)
    (hne : src ≠ dst) (hs : src ≠ Format.binary16) (hd : dst ≠ Format.binary16) (env : Env)
    (hrm : env.rmode = .rn) (h : env.fz = false) (a : Bits src) :
    ConvertPermitted src dst a (convertEval env src dst a) := by
  unfold convertEval
  rw [fcvt_ahp hs hd]
  exact convertEval_permitted hsrc hdst hne { env with ahp := false } hrm h rfl a

/-- Rounding a representable rational gives the same value in every mode. -/
theorem round_fst_of_representable (hf : f.WF) {q : Rat} (h : Representable f q)
    (rm rm' : RoundingMode) : (round f rm q).1 = (round f rm' q).1 := by
  by_cases hq : q = 0
  · subst hq; rw [round_zero, round_zero]
  obtain ⟨be, m, h1, h2, h3, -⟩ := round_of_representable hf rm h hq
  obtain ⟨be', m', h1', h2', h3', -⟩ := round_of_representable hf rm' h hq
  rw [h1, h1']
  exact Value.finite_eq_of_toRat? hf h2 h2' rfl (by rw [← h1, ← h1', h3, h3'])

/-- A widening conversion of the reference gives the same result in every
rounding mode (it is exact). -/
theorem ref_convert_widen {src dst : Format} (hsrc : src.WF) (hdst : dst.WF) (hp : src.p ≤ dst.p)
    (he : src.e ≤ dst.e) (rm rm' : RoundingMode) (a : Bits src) :
    (IEEEFloat.Spec.convert refPolicy rm src dst a).1 =
      (IEEEFloat.Spec.convert refPolicy rm' src dst a).1 := by
  unfold IEEEFloat.Spec.convert
  show (Policy.unpack1 refPolicy a _).1 = (Policy.unpack1 refPolicy a _).1
  unfold Policy.unpack1
  simp only [refPolicy]
  have hv := decode_valid a
  generalize hd : decode a = x at hv
  cases x with
  | nan _ _ => rfl
  | inf _ => rfl
  | finite s be m =>
    simp only [Policy.finite, Policy.roundBits]
    split
    · rfl
    · have hrep : Representable dst (Value.finite s be m : Value src).rat :=
        Representable.widen hsrc hdst hp he ⟨_, hv, rfl⟩
      show (encode (Policy.round refPolicy dst rm _).1) = (encode (Policy.round refPolicy dst rm' _).1)
      unfold Policy.round
      show encode (round dst rm _).1 = encode (round dst rm' _).1
      rw [round_fst_of_representable hdst hrep rm rm']

/-- `float` to `double` (`fcvt Dd, Sn`) is exact: with `FZ` clear, in every
rounding mode, whatever `AHP`, `FZ16` and `DN`, it gives a permitted
conversion result. -/
theorem convertEval_permitted_widen (env : Env) (h : env.fz = false) (a : Bits Format.binary32) :
    ConvertPermitted Format.binary32 Format.binary64 a
      (convertEval env Format.binary32 Format.binary64 a) := by
  have hsrc := Format.binary32_wf
  have hdst := Format.binary64_wf
  have hR := aarch64Policy_sameRounding { env with fz16 := false, ahp := false } h rfl rfl
  unfold convertEval
  rw [fcvt_ahp (by decide) (by decide)]
  refine IEEEFloat.C.convertPermitted_of_agree ?_ (fun e => absurd e (by decide)) (fun _ _ => ?_)
  · exact fun _ _ => convert_isSNaN hdst { env with fz16 := false, ahp := false } rfl _ a
  · show Agree (IEEEFloat.Spec.convert (fcvtPolicy { env with ahp := false })
      ({ env with ahp := false } : Env).mode _ _ a).1 _
    have := IEEEFloat.C.convert_agree hR hsrc hdst ({ env with ahp := false } : Env).mode a
      (convert_isNaN hdst { env with fz16 := false, ahp := false } rfl _ a)
    unfold IEEEFloat.C.convertRef
    rw [← ref_convert_widen hsrc hdst (by decide) (by decide) ({ env with ahp := false } : Env).mode]
    exact this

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
  fmaEval_permitted Format.binary64_wf _ rfl (noFlush_binary64 rfl) _ _ _

/-! ## `double` -/

namespace Double
open IEEEFloat.C.Double

/-- `BinOp.Permitted` on `double`. -/
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop :=
  BinOp.Permitted (f := Format.binary64) op a.toBits b.toBits r.toBits
/-- `UnOp.Permitted` on `double`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop :=
  UnOp.Permitted (f := Format.binary64) op a.toBits r.toBits
/-- `C.FmaPermitted` on `double`. -/
abbrev FmaPermitted (x y z r : T) : Prop :=
  IEEEFloat.C.FmaPermitted (f := Format.binary64) x.toBits y.toBits z.toBits r.toBits
/-- The results C permits for `(float)a`. -/
abbrev ToFloatPermitted (a : T) (r : Single.T) : Prop :=
  ConvertPermitted Format.binary64 Format.binary32 a.toBits r.toBits

-- `toBits` is a `BitVec n`, not syntactically a `Bits f`, so the generic
-- instances are not found by unification at instance transparency; these
-- apply them.
instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := Format.binary64) op a.toBits b.toBits r.toBits
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := Format.binary64) op a.toBits r.toBits
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  IEEEFloat.C.decFmaPermitted (f := Format.binary64) x.toBits y.toBits z.toBits r.toBits
instance (a : T) (r : Single.T) : Decidable (ToFloatPermitted a r) :=
  IEEEFloat.C.decConvertPermitted Format.binary64 Format.binary32 a.toBits r.toBits

/-- The C `double` view is the evaluation at FPCR = 0. -/
theorem eval_add (a b : T) :
    binEval Env.default Format.binary64 .add a.toBits b.toBits = (add a b).toBits := rfl
theorem eval_sub (a b : T) :
    binEval Env.default Format.binary64 .sub a.toBits b.toBits = (sub a b).toBits := rfl
theorem eval_mul (a b : T) :
    binEval Env.default Format.binary64 .mul a.toBits b.toBits = (mul a b).toBits := rfl
theorem eval_div (a b : T) :
    binEval Env.default Format.binary64 .div a.toBits b.toBits = (div a b).toBits := rfl
theorem eval_fmin (a b : T) :
    binEval Env.default Format.binary64 .fmin a.toBits b.toBits = (fmin a b).toBits := rfl
theorem eval_fmax (a b : T) :
    binEval Env.default Format.binary64 .fmax a.toBits b.toBits = (fmax a b).toBits := rfl
theorem eval_sqrt (a : T) :
    unEval Env.default Format.binary64 .sqrt a.toBits = (sqrt a).toBits := rfl
theorem eval_neg (a : T) :
    unEval Env.default Format.binary64 .neg a.toBits = (neg a).toBits := rfl
theorem eval_fabs (a : T) :
    unEval Env.default Format.binary64 .fabs a.toBits = (fabs a).toBits := rfl
theorem eval_fma (x y z : T) :
    fmaEval Env.default Format.binary64 x.toBits y.toBits z.toBits = (fma x y z).toBits := rfl
theorem eval_toFloat (a : T) :
    convertEval Env.default Format.binary64 Format.binary32 a.toBits = (toFloat a).toBits := rfl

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
  have h := noFlush_binary64 (env := Env.default) rfl
  have p := binEval_permitted hf Env.default rfl h
  ⟨p .add a.toBits b.toBits, p .sub a.toBits b.toBits, p .mul a.toBits b.toBits,
   p .div a.toBits b.toBits, p .fmin a.toBits b.toBits, p .fmax a.toBits b.toBits,
   unEval_permitted hf Env.default rfl h .sqrt a.toBits,
   fmaEval_permitted hf Env.default rfl h a.toBits b.toBits c.toBits,
   fneg_permitted (f := Format.binary64) Env.default a.toBits,
   fabs_permitted (f := Format.binary64) Env.default a.toBits,
   convertEval_permitted Format.binary64_wf Format.binary32_wf (by decide) Env.default rfl rfl rfl
     a.toBits⟩

/-- `copysign` and the Annex F conversions to integers (`fcvtzs`/`fcvtzu`,
saturating, invalid when out of range) are permitted. -/
theorem annexF_permitted (a b : T) :
    CopysignPermitted (f := Format.binary64) a.toBits b.toBits (copysign a b).toBits ∧
    ToIntPermitted (f := Format.binary64)
      true 32 a.toBits (toInt32AnnexF a).1.toBitVec (toInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary64)
      true 64 a.toBits (toInt64AnnexF a).1.toBitVec (toInt64AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary64)
      false 32 a.toBits (toUInt32AnnexF a).1.toBitVec (toUInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary64)
      false 64 a.toBits (toUInt64AnnexF a).1.toBitVec (toUInt64AnnexF a).2 :=
  ⟨IEEEFloat.C.copysign_permitted (f := Format.binary64) a.toBits b.toBits,
   fcvtzs_permitted (f := Format.binary64) Env.default rfl rfl 32 a.toBits, fcvtzs_permitted (f := Format.binary64) Env.default rfl rfl 64 a.toBits,
   fcvtzu_permitted (f := Format.binary64) Env.default rfl rfl 32 a.toBits, fcvtzu_permitted (f := Format.binary64) Env.default rfl rfl 64 a.toBits⟩

end Double

/-! ## `float` -/

namespace Single
open IEEEFloat.C.Single

/-- `BinOp.Permitted` on `float`. -/
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop :=
  BinOp.Permitted (f := Format.binary32) op a.toBits b.toBits r.toBits
/-- `UnOp.Permitted` on `float`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop :=
  UnOp.Permitted (f := Format.binary32) op a.toBits r.toBits
/-- `C.FmaPermitted` on `float`. -/
abbrev FmaPermitted (x y z r : T) : Prop :=
  IEEEFloat.C.FmaPermitted (f := Format.binary32) x.toBits y.toBits z.toBits r.toBits
/-- The results C permits for `(double)a`. -/
abbrev ToDoublePermitted (a : T) (r : Double.T) : Prop :=
  ConvertPermitted Format.binary32 Format.binary64 a.toBits r.toBits

instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := Format.binary32) op a.toBits b.toBits r.toBits
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := Format.binary32) op a.toBits r.toBits
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  IEEEFloat.C.decFmaPermitted (f := Format.binary32) x.toBits y.toBits z.toBits r.toBits
instance (a : T) (r : Double.T) : Decidable (ToDoublePermitted a r) :=
  IEEEFloat.C.decConvertPermitted Format.binary32 Format.binary64 a.toBits r.toBits

theorem eval_add (a b : T) :
    binEval Env.default Format.binary32 .add a.toBits b.toBits = (add a b).toBits := rfl
theorem eval_sub (a b : T) :
    binEval Env.default Format.binary32 .sub a.toBits b.toBits = (sub a b).toBits := rfl
theorem eval_mul (a b : T) :
    binEval Env.default Format.binary32 .mul a.toBits b.toBits = (mul a b).toBits := rfl
theorem eval_div (a b : T) :
    binEval Env.default Format.binary32 .div a.toBits b.toBits = (div a b).toBits := rfl
theorem eval_fmin (a b : T) :
    binEval Env.default Format.binary32 .fmin a.toBits b.toBits = (fmin a b).toBits := rfl
theorem eval_fmax (a b : T) :
    binEval Env.default Format.binary32 .fmax a.toBits b.toBits = (fmax a b).toBits := rfl
theorem eval_sqrt (a : T) :
    unEval Env.default Format.binary32 .sqrt a.toBits = (sqrt a).toBits := rfl
theorem eval_neg (a : T) :
    unEval Env.default Format.binary32 .neg a.toBits = (neg a).toBits := rfl
theorem eval_fabs (a : T) :
    unEval Env.default Format.binary32 .fabs a.toBits = (fabs a).toBits := rfl
theorem eval_fma (x y z : T) :
    fmaEval Env.default Format.binary32 x.toBits y.toBits z.toBits = (fma x y z).toBits := rfl
theorem eval_toDouble (a : T) :
    convertEval Env.default Format.binary32 Format.binary64 a.toBits = (toDouble a).toBits := rfl

/-- The C `float` operations of the A64 view give permitted results. -/
theorem a64_permitted (a b c : T) :
    BinPermitted .add a b (add a b) ∧ BinPermitted .sub a b (sub a b) ∧
    BinPermitted .mul a b (mul a b) ∧ BinPermitted .div a b (div a b) ∧
    BinPermitted .fmin a b (fmin a b) ∧ BinPermitted .fmax a b (fmax a b) ∧
    UnPermitted .sqrt a (sqrt a) ∧ FmaPermitted a b c (fma a b c) ∧
    UnPermitted .neg a (neg a) ∧ UnPermitted .fabs a (fabs a) ∧
    ToDoublePermitted a (toDouble a) :=
  have hf := Format.binary32_wf
  have h := noFlush_binary32 (env := Env.default) rfl
  have p := binEval_permitted hf Env.default rfl h
  ⟨p .add a.toBits b.toBits, p .sub a.toBits b.toBits, p .mul a.toBits b.toBits,
   p .div a.toBits b.toBits, p .fmin a.toBits b.toBits, p .fmax a.toBits b.toBits,
   unEval_permitted hf Env.default rfl h .sqrt a.toBits,
   fmaEval_permitted hf Env.default rfl h a.toBits b.toBits c.toBits,
   fneg_permitted (f := Format.binary32) Env.default a.toBits,
   fabs_permitted (f := Format.binary32) Env.default a.toBits,
   convertEval_permitted Format.binary32_wf Format.binary64_wf (by decide) Env.default rfl rfl rfl
     a.toBits⟩

/-- `copysign` and the Annex F conversions to integers are permitted. -/
theorem annexF_permitted (a b : T) :
    CopysignPermitted (f := Format.binary32) a.toBits b.toBits (copysign a b).toBits ∧
    ToIntPermitted (f := Format.binary32)
      true 32 a.toBits (toInt32AnnexF a).1.toBitVec (toInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary32)
      true 64 a.toBits (toInt64AnnexF a).1.toBitVec (toInt64AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary32)
      false 32 a.toBits (toUInt32AnnexF a).1.toBitVec (toUInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary32)
      false 64 a.toBits (toUInt64AnnexF a).1.toBitVec (toUInt64AnnexF a).2 :=
  ⟨IEEEFloat.C.copysign_permitted (f := Format.binary32) a.toBits b.toBits,
   fcvtzs_permitted (f := Format.binary32) Env.default rfl rfl 32 a.toBits, fcvtzs_permitted (f := Format.binary32) Env.default rfl rfl 64 a.toBits,
   fcvtzu_permitted (f := Format.binary32) Env.default rfl rfl 32 a.toBits, fcvtzu_permitted (f := Format.binary32) Env.default rfl rfl 64 a.toBits⟩

end Single

end C
end AArch64Float
