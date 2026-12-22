/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.API
public import X86Float.X87.APIEnv
public import X86Float.X87.Theory.Arith
public import IEEEFloat.Theory.RoundIntegral
public import IEEEFloat.Fast.Cmp

open IEEEFloat

@[expose] public section

/-!
# x87: `frndint`

`FRNDINT` (Intel SDM Vol. 2A) rounds `ST(0)` to an integral value in the
rounding control's mode.  With every exception masked:

* the result is `Spec.roundIntegral x87Policy` in that mode with inexact
  raised when the value changes (`roundToIntegralExact`, IEEE 754-2019
  §5.9); infinities, zeros and integral values are returned unchanged, and
  a zero result has the operand's sign;
* a signalling NaN is quieted with invalid, a quiet NaN is returned;
* a denormal or pseudo-denormal operand raises the denormal-operand flag
  (the SDM's `#D`, "source operand is a denormal value"); an unsupported
  encoding gives the indefinite with invalid;
* `C1` is 1 when the result was rounded up in magnitude, as for the other
  arithmetic instructions;
* precision control does not apply (SDM Vol. 1 §8.1.5.2 lists the
  instructions it affects, and `frndint` is not among them): the result is
  an integer, rounded once, whatever `PC` is.

`X87.Ext.frndintWith rc x` returns the result and status, `X87.Ext.frndint x`
the result in round to nearest.  Compiled code runs
`X87.Fast.frndint`, which rounds with `IEEEFloat.Fast.roundIntegralN` and
decides `C1` by comparing the encodings.
-/

namespace X86Float
namespace X87

/-- Rounding an operand to an integral value in mode `rm`. -/
def roundInt (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, d) =>
    let r := Spec.roundIntegral x87Policy fmt rm true a
    let fl := markDE (d || a.isSubnormal) [a] r.2
    (ofCanon r.1, { flags := fl, c1 := roundedUp (decode a).rat (decode r.1) fl })
  | none => unsupportedResult

/-- `frndint` on `ST(0)` in mode `rm`. -/
def frndint (rm : RoundingMode) (x : F80) : F80 × Status := roundInt rm (reg x)

/-- `frndint` under the whole control and status words: the rounding
control's mode, precision control ignored; an unmasked invalid or
denormal exception leaves `ST(0)` unchanged, an unmasked precision
exception writes the result (Intel SDM Vol. 1 §8.5). -/
def execFrndint (env : Env) (x : F80) : Option (Step F80) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (frndint env.mode x) false false none

namespace Ext

/-- `frndint` under an x87 environment. -/
def frndintEnv (env : Env) (x : Ext) : Option (Step Ext) :=
  (X87.execFrndint env x.toBits).map (Step.map ofBits)

/-- `frndint`, in rounding mode `rc`. -/
def frndintWith (rc : RoundingMode) (x : Ext) : Ext × Status := lift (X87.frndint rc x.toBits)
@[inherit_doc frndintWith] def frndint (x : Ext) : Ext := (frndintWith .nearestEven x).1

end Ext

namespace Fast

/-- `C1` of `frndint` from the order of the operand `a` and the result `r`
(of the same sign): the result is larger in magnitude. -/
@[inline] def upKey (a r : Bits fmt) : Bool :=
  IEEEFloat.Fast.cmpKeyB a r == (if a.sign then Spec.Cmp.gt else Spec.Cmp.lt)

/-- `frndint` on the integer kernel; `C1` from the order of the encodings. -/
@[inline] def roundIntK (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, d) =>
    let r := IEEEFloat.Fast.roundIntegralN x87Policy fmt rm true a
    let fl := markDE (d || a.isSubnormal) [a] r.2
    (ofCanon r.1, { flags := fl, c1 := fl.precision && upKey a r.1 })
  | none => unsupportedResult

/-- `Ext.frndintWith` on the kernel. -/
def frndint (rm : RoundingMode) (x : Ext) : Ext × Status := Ext.lift (roundIntK rm (reg x.toBits))

/-- `Ext.frndint` on the kernel. -/
def Ext.frndint (x : Ext) : Ext := (Fast.frndint .nearestEven x).1

theorem wf : fmt.WF := by decide
theorem pe : fmt.fracBits ≤ fmt.bias := by decide
theorem noFlush : x87Policy.flushInput fmt = none := rfl

theorem precision_finite (rm : RoundingMode) (a : Bits fmt)
    (h : (Spec.roundIntegral x87Policy fmt rm true a).2.precision = true) : a.isFinite = true := by
  cases hn : a.isNaN
  · cases hi : a.isInf
    · unfold Bits.isFinite; unfold Bits.isNaN at hn; unfold Bits.isInf at hi
      generalize decode a = v at hn hi; cases v <;> simp_all [Value.isNaN, Value.isInf, Value.isFinite]
    · rw [Spec.roundIntegral_of_isInf x87Policy noFlush X87.x87Policy_nan_lawful rm true a hi] at h
      cases h
  · unfold Spec.roundIntegral Policy.unpack1 at h
    rw [noFlush] at h
    simp only [x87Policy, X87.propagate, List.filter, hn] at h
    cases h

theorem c1_eq (rm : RoundingMode) (a : Bits fmt) (fl : Flags)
    (hfl : fl.precision = (Spec.roundIntegral x87Policy fmt rm true a).2.precision) :
    roundedUp (decode a).rat (decode (Spec.roundIntegral x87Policy fmt rm true a).1) fl =
      (fl.precision && upKey a (Spec.roundIntegral x87Policy fmt rm true a).1) := by
  cases hp : fl.precision
  · unfold roundedUp; rw [hp]; rfl
  rw [hp] at hfl
  have ha := precision_finite rm a hfl.symm
  have hfin := Spec.roundIntegral_finite x87Policy wf pe noFlush X87.x87Policy_nan_lawful rm true a ha
  have hsgn := Spec.roundIntegral_sign x87Policy wf pe noFlush X87.x87Policy_nan_lawful rm true a ha
  generalize Spec.roundIntegral x87Policy fmt rm true a = r at hfin hsgn
  obtain ⟨hr, -⟩ := hfin
  have hrf : r.1.isFinite = true := by
    unfold Bits.isFinite; unfold Bits.toRat? at hr
    generalize decode r.1 = v at hr; cases v <;> simp_all [Value.toRat?, Value.isFinite]
  unfold upKey
  rw [IEEEFloat.Fast.cmpKeyB_eq (by decide), Ref.cmp_eq_spec]
  have hda := Ref.decode_sign a
  have hdr := Ref.decode_sign r.1
  unfold roundedUp
  rw [hp]
  have hv : ∃ s be m, decode r.1 = .finite s be m := by
    unfold Bits.isFinite at hrf
    generalize decode r.1 = v at hrf; cases v <;> simp_all [Value.isFinite]
  obtain ⟨s, be, m, hv⟩ := hv
  rw [hv]
  simp only [Bool.true_and]
  rw [← hv]
  have hlt := Spec.cmp_lt_iff_of_finite ha hrf
  have hgt := Spec.cmp_gt_iff_of_finite ha hrf
  cases hs : a.sign
  · have h1 : 0 ≤ (decode a).rat := Spec.rat_nonneg_of_sign_false (by rw [hda, hs])
    have h2 : 0 ≤ (decode r.1).rat := Spec.rat_nonneg_of_sign_false (by rw [hdr, hsgn, hs])
    have e1 : (if (decode a).rat < 0 then -(decode a).rat else (decode a).rat) = (decode a).rat := by
      split <;> grind
    have e2 : (if (decode r.1).rat < 0 then -(decode r.1).rat else (decode r.1).rat) =
        (decode r.1).rat := by split <;> grind
    rw [e1, e2]
    generalize Spec.cmp fmt a r.1 = c at hlt hgt
    cases c <;> simp_all
  · have h1 : (decode a).rat ≤ 0 := Spec.rat_nonpos_of_sign_true (by rw [hda, hs])
    have h2 : (decode r.1).rat ≤ 0 := Spec.rat_nonpos_of_sign_true (by rw [hdr, hsgn, hs])
    have e1 : (if (decode a).rat < 0 then -(decode a).rat else (decode a).rat) = -(decode a).rat := by
      split <;> grind
    have e2 : (if (decode r.1).rat < 0 then -(decode r.1).rat else (decode r.1).rat) =
        -(decode r.1).rat := by split <;> grind
    rw [e1, e2]
    have : -(decode a).rat < -(decode r.1).rat ↔ (decode r.1).rat < (decode a).rat := by
      constructor <;> intro h <;> grind
    generalize Spec.cmp fmt a r.1 = c at hlt hgt
    cases c <;> simp_all

theorem roundIntK_eq (rm : RoundingMode) (x : Operand) : roundIntK rm x = X87.roundInt rm x := by
  unfold X87.roundInt roundIntK
  cases x with
  | none => rfl
  | some p =>
    obtain ⟨a, d⟩ := p
    dsimp only
    rw [IEEEFloat.Fast.roundIntegralN_eq x87Policy wf pe,
      c1_eq rm a _ (by unfold markDE; split <;> rfl)]

end Fast

@[csimp] theorem Ext.frndintWith_eq_fast : @Ext.frndintWith = @Fast.frndint := by
  funext rm x
  unfold Ext.frndintWith Fast.frndint X87.frndint
  rw [Fast.roundIntK_eq]

/-- `Ext.frndintEnv` on the kernel. -/
def Fast.Ext.frndintEnv (env : Env) (x : Ext) : Option (Step Ext) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (Fast.frndint env.mode x) false false none

@[csimp] theorem Ext.frndintEnv_eq_fast : @Ext.frndintEnv = @Fast.Ext.frndintEnv := by
  funext env x
  unfold Ext.frndintEnv Fast.Ext.frndintEnv X87.execFrndint
  rw [Option.map_map]
  congr 1; funext pc
  rw [← Ext.frndintWith_eq_fast]
  rw [Function.comp_apply, ← Fast.resolve_map_none]
  rfl

@[csimp] theorem Ext.frndint_eq_fast : @Ext.frndint = @Fast.Ext.frndint := by
  funext x
  unfold Ext.frndint Fast.Ext.frndint
  rw [Ext.frndintWith_eq_fast]

end X87
end X86Float
