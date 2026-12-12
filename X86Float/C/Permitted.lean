/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float.Theory.NaNRel

/-!
# Results C permits

C (Annex F) fixes every result bit of an operation except the sign and payload
of a NaN result. `Permitted op args r` says that `r` is a result C allows. That
means `r` equals the x86 result, or both are NaNs (`NaNRel`). It gives a
compiler a target-independent semantics:

* `BinOp.eval` and `UnOp.eval` are evaluation functions: the x86 result in the
  default environment. `eval_permitted` says the evaluation is permitted.
* `x86_permitted` says the SSE instruction's result (`F64.add` etc.) is
  permitted. That is immediate, because the C view is defined on the x86
  operations.
* `permitted_iff` makes the predicate explicit: a non-NaN x86 result is forced
  exactly, and a NaN x86 result allows any NaN.
* `Permitted.congr` makes it compositional. An interpreter that only computes
  its operands up to `NaNRel` still produces permitted results.

`fmin`/`fmax` are included. `copysign` and `signbit` are deliberately not
included, because they observe a NaN's sign, which `NaNRel` forgets.
-/

namespace X86Float
namespace C

variable {f : Format}

/-- Value-returning binary operations of the C view. -/
inductive BinOp
  | add | sub | mul | div | fmin | fmax
  deriving DecidableEq, Repr

/-- Value-returning unary operations of the C view. -/
inductive UnOp
  | sqrt | neg | fabs
  deriving DecidableEq, Repr

/-- The x86 result of a binary operation, in the default environment. -/
def BinOp.eval (f : Format) : BinOp → Bits f → Bits f → Bits f
  | .add, a, b => (Spec.add f .nearestEven a b).1
  | .sub, a, b => (Spec.sub f .nearestEven a b).1
  | .mul, a, b => (Spec.mul f .nearestEven a b).1
  | .div, a, b => (Spec.div f .nearestEven a b).1
  | .fmin, a, b => C.fmin a b
  | .fmax, a, b => C.fmax a b

/-- The x86 result of a unary operation, in the default environment. -/
def UnOp.eval (f : Format) : UnOp → Bits f → Bits f
  | .sqrt, a => (Spec.sqrt f .nearestEven a).1
  | .neg, a => Spec.neg f a
  | .fabs, a => Spec.abs f a

/-- The x86 result of `fma`, in the default environment. -/
def fmaEval (f : Format) (x y z : Bits f) : Bits f := (Spec.fma f .nearestEven x y z).1

/-- C permits `r` as the result of `op a b`. -/
def BinOp.Permitted (op : BinOp) (a b r : Bits f) : Prop := NaNRel r (op.eval f a b)
/-- C permits `r` as the result of `op a`. -/
def UnOp.Permitted (op : UnOp) (a r : Bits f) : Prop := NaNRel r (op.eval f a)
/-- C permits `r` as the result of `fma x y z`. -/
def FmaPermitted (x y z r : Bits f) : Prop := NaNRel r (fmaEval f x y z)

instance (op : BinOp) (a b r : Bits f) : Decidable (op.Permitted a b r) :=
  inferInstanceAs (Decidable (NaNRel _ _))
instance (op : UnOp) (a r : Bits f) : Decidable (op.Permitted a r) :=
  inferInstanceAs (Decidable (NaNRel _ _))
instance (x y z r : Bits f) : Decidable (FmaPermitted x y z r) :=
  inferInstanceAs (Decidable (NaNRel _ _))

theorem BinOp.eval_permitted (op : BinOp) (a b : Bits f) : op.Permitted a b (op.eval f a b) :=
  NaNRel.refl _
theorem UnOp.eval_permitted (op : UnOp) (a : Bits f) : op.Permitted a (op.eval f a) :=
  NaNRel.refl _
theorem fmaEval_permitted (x y z : Bits f) : FmaPermitted x y z (fmaEval f x y z) :=
  NaNRel.refl _

/-- Explicit form: a non-NaN x86 result is forced exactly; a NaN result allows any NaN. -/
theorem permitted_iff (x86 r : Bits f) :
    NaNRel r x86 ↔ if x86.isNaN then r.isNaN = true else r = x86 := by
  constructor
  · intro h
    cases hx : x86.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      exact (NaNRel.symm h).eq_of_not_isNaN hx |>.symm
    · simp only [ite_true]; rw [h.isNaN_eq]; exact hx
  · intro h
    cases hx : x86.isNaN
    · simp only [hx, Bool.false_eq_true, ite_false] at h; subst h; exact NaNRel.refl _
    · simp only [hx, ite_true] at h; exact NaNRel.of_isNaN h hx

theorem BinOp.permitted_iff (op : BinOp) (a b r : Bits f) :
    op.Permitted a b r ↔
      if (op.eval f a b).isNaN then r.isNaN = true else r = op.eval f a b :=
  C.permitted_iff _ _

/-- Evaluating on operands related by `NaNRel` gives `NaNRel`-related results. -/
theorem BinOp.eval_congr (hf : f.WF) (op : BinOp) {a a' b b' : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') : NaNRel (op.eval f a b) (op.eval f a' b') := by
  cases op
  · exact NaNRel.add hf _ ha hb
  · exact NaNRel.sub hf _ ha hb
  · exact NaNRel.mul hf _ ha hb
  · exact NaNRel.div hf _ ha hb
  · exact NaNRel.fmin hf ha hb
  · exact NaNRel.fmax hf ha hb

theorem UnOp.eval_congr (hf : f.WF) (op : UnOp) {a a' : Bits f} (ha : NaNRel a a') :
    NaNRel (op.eval f a) (op.eval f a') := by
  cases op
  · exact NaNRel.sqrt hf _ ha
  · exact NaNRel.neg ha
  · exact NaNRel.abs ha

theorem fmaEval_congr (hf : f.WF) {x x' y y' z z' : Bits f}
    (hx : NaNRel x x') (hy : NaNRel y y') (hz : NaNRel z z') :
    NaNRel (fmaEval f x y z) (fmaEval f x' y' z') :=
  NaNRel.fma hf _ hx hy hz

/-- Compositionality: a result permitted on `NaNRel`-related operands is permitted. -/
theorem BinOp.Permitted.congr (hf : f.WF) {op : BinOp} {a a' b b' r : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') (h : op.Permitted a' b' r) : op.Permitted a b r :=
  NaNRel.trans h (NaNRel.symm (op.eval_congr hf ha hb))

theorem UnOp.Permitted.congr (hf : f.WF) {op : UnOp} {a a' r : Bits f}
    (ha : NaNRel a a') (h : op.Permitted a' r) : op.Permitted a r :=
  NaNRel.trans h (NaNRel.symm (op.eval_congr hf ha))

theorem FmaPermitted.congr (hf : f.WF) {x x' y y' z z' r : Bits f}
    (hx : NaNRel x x') (hy : NaNRel y y') (hz : NaNRel z z') (h : FmaPermitted x' y' z' r) :
    FmaPermitted x y z r :=
  NaNRel.trans h (NaNRel.symm (fmaEval_congr hf hx hy hz))

namespace Double

/-- The C `double` view of `BinOp.eval`, agreeing with `C.Double.add` etc. -/
theorem eval_add (a b : T) : BinOp.eval Format.binary64 .add a b = add a b := rfl
theorem eval_sub (a b : T) : BinOp.eval Format.binary64 .sub a b = sub a b := rfl
theorem eval_mul (a b : T) : BinOp.eval Format.binary64 .mul a b = mul a b := rfl
theorem eval_div (a b : T) : BinOp.eval Format.binary64 .div a b = div a b := rfl
theorem eval_fmin (a b : T) : BinOp.eval Format.binary64 .fmin a b = fmin a b := rfl
theorem eval_fmax (a b : T) : BinOp.eval Format.binary64 .fmax a b = fmax a b := rfl
theorem eval_sqrt (a : T) : UnOp.eval Format.binary64 .sqrt a = sqrt a := rfl
theorem eval_neg (a : T) : UnOp.eval Format.binary64 .neg a = neg a := rfl
theorem eval_fabs (a : T) : UnOp.eval Format.binary64 .fabs a = fabs a := rfl
theorem eval_fma (x y z : T) : fmaEval Format.binary64 x y z = fma x y z := rfl

/-- The SSE2 instructions' results (`addsd`, `subsd`, `mulsd`, `divsd`, `sqrtsd`,
`vfmadd`) are permitted results of the C operations. -/
theorem x86_permitted (a b c : T) :
    BinOp.Permitted (f := Format.binary64) .add a b (F64.add a b) ∧ BinOp.Permitted (f := Format.binary64) .sub a b (F64.sub a b) ∧
    BinOp.Permitted (f := Format.binary64) .mul a b (F64.mul a b) ∧ BinOp.Permitted (f := Format.binary64) .div a b (F64.div a b) ∧
    UnOp.Permitted (f := Format.binary64) .sqrt a (F64.sqrt a) ∧ FmaPermitted (f := Format.binary64) a b c (F64.fma a b c) :=
  ⟨NaNRel.refl _, NaNRel.refl _, NaNRel.refl _, NaNRel.refl _, NaNRel.refl _, NaNRel.refl _⟩

/-- `0.0 / 0.0`: any NaN is permitted, e.g. the negative default NaN x86 produces. -/
theorem zero_div_zero_permitted (r : T) (hr : isnan r = true) :
    BinOp.Permitted (f := Format.binary64) .div 0#64 0#64 r :=
  NaNRel.of_isNaN hr (by decide)

end Double

namespace Single

theorem eval_add (a b : T) : BinOp.eval Format.binary32 .add a b = add a b := rfl
theorem eval_sub (a b : T) : BinOp.eval Format.binary32 .sub a b = sub a b := rfl
theorem eval_mul (a b : T) : BinOp.eval Format.binary32 .mul a b = mul a b := rfl
theorem eval_div (a b : T) : BinOp.eval Format.binary32 .div a b = div a b := rfl
theorem eval_fmin (a b : T) : BinOp.eval Format.binary32 .fmin a b = fmin a b := rfl
theorem eval_fmax (a b : T) : BinOp.eval Format.binary32 .fmax a b = fmax a b := rfl
theorem eval_sqrt (a : T) : UnOp.eval Format.binary32 .sqrt a = sqrt a := rfl
theorem eval_neg (a : T) : UnOp.eval Format.binary32 .neg a = neg a := rfl
theorem eval_fabs (a : T) : UnOp.eval Format.binary32 .fabs a = fabs a := rfl
theorem eval_fma (x y z : T) : fmaEval Format.binary32 x y z = fma x y z := rfl

/-- The SSE instructions' results (`addss`, …, `vfmadd`) are permitted. -/
theorem x86_permitted (a b c : T) :
    BinOp.Permitted (f := Format.binary32) .add a b (F32.add a b) ∧ BinOp.Permitted (f := Format.binary32) .sub a b (F32.sub a b) ∧
    BinOp.Permitted (f := Format.binary32) .mul a b (F32.mul a b) ∧ BinOp.Permitted (f := Format.binary32) .div a b (F32.div a b) ∧
    UnOp.Permitted (f := Format.binary32) .sqrt a (F32.sqrt a) ∧ FmaPermitted (f := Format.binary32) a b c (F32.fma a b c) :=
  ⟨NaNRel.refl _, NaNRel.refl _, NaNRel.refl _, NaNRel.refl _, NaNRel.refl _, NaNRel.refl _⟩

theorem zero_div_zero_permitted (r : T) (hr : isnan r = true) :
    BinOp.Permitted (f := Format.binary32) .div 0#32 0#32 r :=
  NaNRel.of_isNaN hr (by decide)

end Single

end C
end X86Float
