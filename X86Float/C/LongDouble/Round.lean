/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.LongDouble.Permitted
public import X86Float.X87.RoundInt
public import X86Float.X87.Theory.Basic
public import IEEEFloat.C.Round

open IEEEFloat

@[expose] public section

/-!
# Rounding to integers in the C view: `long double` on x86-64

`rintl` … `llrintl` on the x87 format, as the x87 computes them:

* `rintl` is `frndint` under the rounding control `rm`;
* `nearbyintl`, `floorl`, `ceill`, `truncl` and `roundevenl` are `frndint`
  under `rm`, `.down`, `.up`, `.towardZero` and `.nearestEven`, with the
  precision flag discarded (C forbids inexact for `nearbyintl` and leaves it
  unspecified for the others);
* `roundl` (ties away, which the rounding control cannot select) is the
  generic rounding of the operand's value in `.nearestAway`, as `frndint`
  computes it, with the precision flag discarded;
* `lrintl` and `llrintl` are `fistp m64int` under `rm`.

Each function has a form `fWith rm a` returning the result and the C
flags, and `f a` in round to nearest.  The results are read as the other
`long double` results are (`X86Float/C/LongDouble/Permitted.lean`): for an
operand that is not unsupported, the result's value must be permitted for
the operand's value.  `round_permitted` and `lrint_permitted` say that
every result is.
-/

namespace X86Float
namespace C
namespace LongDouble

open X87
open IEEEFloat.C (RoundFn RoundPermitted LrintPermitted QuietsQNaN toIntFlagsOK)

/-- The flags `frndintC` reports, from the instruction's flags. -/
def keepFlags (keep : Bool) (fl : Flags) : Flags :=
  if keep then fl else { fl with precision := false }

/-- `frndint` in direction `rm`, the precision flag kept when `keep`. -/
def frndintC (rm : RoundingMode) (keep : Bool) (a : T) : T × Flags :=
  let r := Ext.frndintWith rm a
  (r.1, keepFlags keep r.2.flags)

/-- `fistp m64int` in mode `rm` on the operand's reading: `Spec.toInt` of
the value, the integer indefinite with invalid for an unsupported operand. -/
def lrintOp (rm : RoundingMode) : Option (Bits X87.fmt × Bool) → BitVec 64 × Flags
  | some (a, _) => Spec.toInt x87Policy X87.fmt rm true 64 a
  | none => (X86Float.intIndefinite 64, { invalid := true })

/-- `rintl`: `frndint`. -/
def rintWith (rm : RoundingMode) (a : T) : T × Flags := frndintC rm true a
@[inherit_doc rintWith] def rint (a : T) : T := (rintWith .nearestEven a).1
/-- `nearbyintl`: `frndint`, without inexact. -/
def nearbyintWith (rm : RoundingMode) (a : T) : T × Flags := frndintC rm false a
@[inherit_doc nearbyintWith] def nearbyint (a : T) : T := (nearbyintWith .nearestEven a).1
/-- `truncl`. -/
def truncWith (_rm : RoundingMode) (a : T) : T × Flags := frndintC .towardZero false a
@[inherit_doc truncWith] def trunc (a : T) : T := (truncWith .nearestEven a).1
/-- `floorl`. -/
def floorWith (_rm : RoundingMode) (a : T) : T × Flags := frndintC .down false a
@[inherit_doc floorWith] def floor (a : T) : T := (floorWith .nearestEven a).1
/-- `ceill`. -/
def ceilWith (_rm : RoundingMode) (a : T) : T × Flags := frndintC .up false a
@[inherit_doc ceilWith] def ceil (a : T) : T := (ceilWith .nearestEven a).1
/-- `roundl`: ties away from zero. -/
def roundWith (_rm : RoundingMode) (a : T) : T × Flags := frndintC .nearestAway false a
@[inherit_doc roundWith] def round (a : T) : T := (roundWith .nearestEven a).1
/-- `roundevenl`. -/
def roundevenWith (_rm : RoundingMode) (a : T) : T × Flags := frndintC .nearestEven false a
@[inherit_doc roundevenWith] def roundeven (a : T) : T := (roundevenWith .nearestEven a).1
/-- `lrintl`: `fistp m64int`. -/
def lrintWith (rm : RoundingMode) (a : T) : Int64 × Flags :=
  let r := lrintOp rm a.toBits.operand; (Int64.ofBitVec r.1, r.2)

/-! ## The results C permits -/

/-- C permits the result `r` and flags `fl` for the rounding function `fn`
on `x`: for an operand that is not unsupported, the result's value is
permitted for the operand's value (an unsupported result only for a
signalling NaN). -/
def RoundPermittedL (fn : RoundFn) (rm : RoundingMode) (x r : T) (fl : Flags) : Prop :=
  OnOperand (fun a => ValueWith a.isSNaN (fun b => RoundPermitted fn rm a b fl) r) x.toBits.operand

/-- C permits the value `r` and flags `fl` for `lrintl(x)`. -/
def LrintPermittedL (rm : RoundingMode) (x : T) (r : BitVec 64) (fl : Flags) : Prop :=
  OnOperand (fun a => LrintPermitted rm 64 a r fl) x.toBits.operand

instance (fn : RoundFn) (rm : RoundingMode) (x r : T) (fl : Flags) :
    Decidable (RoundPermittedL fn rm x r fl) :=
  decOnOperand (fun a => ValueWith a.isSNaN (fun b => RoundPermitted fn rm a b fl) r) _

instance (rm : RoundingMode) (x : T) (r : BitVec 64) (fl : Flags) :
    Decidable (LrintPermittedL rm x r fl) :=
  decOnOperand (fun a => LrintPermitted rm 64 a r fl) _

private theorem hf : X87.fmt.WF := Format.x87_wf
private theorem hpe : X87.fmt.fracBits ≤ X87.fmt.bias := by decide

theorem quietsQNaN : QuietsQNaN x87Policy X87.fmt := by
  intro a hn hs
  refine ⟨NaN.quiet a, ?_, Bits.isQNaN_of_isSNaN (Bits.isNaN_quiet hf hn) (Bits.isSNaN_quiet hf hn)⟩
  show X87.propagate [a] = _
  simp [X87.propagate, List.filter, hn, hs]

private theorem rint87 (rm : RoundingMode) (a : Bits X87.fmt) :
    RoundPermitted .rint rm a (Spec.roundIntegral x87Policy X87.fmt rm true a).1
      (Spec.roundIntegral x87Policy X87.fmt rm true a).2 :=
  IEEEFloat.C.roundIntegral_permitted x87Policy hf hpe rfl X87.x87Policy_nan_lawful quietsQNaN
    .rint rm a

private theorem markDE_inv (m : Bool) (ops : List (Bits X87.fmt)) (fl : Flags) :
    (markDE m ops fl).invalid = fl.invalid ∧ toIntFlagsOK (markDE m ops fl) = toIntFlagsOK fl ∧
      (markDE m ops fl).precision = fl.precision := by
  unfold markDE; split <;> exact ⟨rfl, rfl, rfl⟩

/-- `frndintC` on the operand's reading. -/
def frndintOp (rm : RoundingMode) (keep : Bool) (o : Option (Bits X87.fmt × Bool)) : T × Flags :=
  let r := Ext.lift (X87.roundInt rm o)
  (r.1, keepFlags keep r.2.flags)

theorem frndintC_eq (rm : RoundingMode) (keep : Bool) (x : T) :
    frndintC rm keep x = frndintOp rm keep x.toBits.operand := rfl

-- Stated on variables, so that the kernel never evaluates an operand.
private theorem onOperand_some (p : Bits X87.fmt → Prop) (a : Bits X87.fmt) (d : Bool) :
    OnOperand p (some (a, d)) = p a := rfl

private theorem frndintOp_some (rm : RoundingMode) (keep : Bool) (a : Bits X87.fmt) (d : Bool) :
    frndintOp rm keep (some (a, d)) =
      (Ext.ofBits (ofCanon (Spec.roundIntegral x87Policy X87.fmt rm true a).1),
        keepFlags keep (markDE (d || a.isSubnormal) [a]
          (Spec.roundIntegral x87Policy X87.fmt rm true a).2)) := rfl

private theorem canon (p : Bits X87.fmt → Prop) {any : Bool} {r : Bits X87.fmt} (h : p r) :
    ValueWith any p (Ext.ofBits (ofCanon r)) := by
  show ValueOf any p (Ext.ofBits (XBits.ofCanon r)).toBits.operand
  rw [Ext.toBits_ofBits, XBits.operand_ofCanon]; exact h

private theorem rintOp (rm : RoundingMode) (o : Option (Bits X87.fmt × Bool)) :
    OnOperand (fun a => ValueWith a.isSNaN
      (fun b => RoundPermitted .rint rm a b (frndintOp rm true o).2) (frndintOp rm true o).1) o := by
  rcases o with _ | ⟨a, d⟩
  · trivial
  rw [onOperand_some, frndintOp_some]
  obtain ⟨h1, h2, h3⟩ := markDE_inv (d || a.isSubnormal) [a]
    (Spec.roundIntegral x87Policy X87.fmt rm true a).2
  exact canon _ (RoundPermitted.of_flags (rint87 rm a) h1 h2 h3)

private theorem clearOp (fn : RoundFn) (hfn : fn ≠ .rint) (rm : RoundingMode)
    (o : Option (Bits X87.fmt × Bool)) :
    OnOperand (fun a => ValueWith a.isSNaN
      (fun b => RoundPermitted fn rm a b (frndintOp (fn.mode rm) false o).2)
      (frndintOp (fn.mode rm) false o).1) o := by
  rcases o with _ | ⟨a, d⟩
  · trivial
  rw [onOperand_some, frndintOp_some]
  obtain ⟨h1, h2, -⟩ := markDE_inv (d || a.isSubnormal) [a]
    (Spec.roundIntegral x87Policy X87.fmt (fn.mode rm) true a).2
  exact canon _ (RoundPermitted.clear hfn (rint87 (fn.mode rm) a) h1 h2 rfl)

theorem rint_permitted (rm : RoundingMode) (x : T) :
    RoundPermittedL .rint rm x (rintWith rm x).1 (rintWith rm x).2 :=
  rintOp rm x.toBits.operand

theorem nearbyint_permitted (rm : RoundingMode) (x : T) :
    RoundPermittedL .nearbyint rm x (nearbyintWith rm x).1 (nearbyintWith rm x).2 :=
  clearOp .nearbyint (by decide) rm x.toBits.operand
theorem trunc_permitted (rm : RoundingMode) (x : T) :
    RoundPermittedL .trunc rm x (truncWith rm x).1 (truncWith rm x).2 :=
  clearOp .trunc (by decide) rm x.toBits.operand
theorem floor_permitted (rm : RoundingMode) (x : T) :
    RoundPermittedL .floor rm x (floorWith rm x).1 (floorWith rm x).2 :=
  clearOp .floor (by decide) rm x.toBits.operand
theorem ceil_permitted (rm : RoundingMode) (x : T) :
    RoundPermittedL .ceil rm x (ceilWith rm x).1 (ceilWith rm x).2 :=
  clearOp .ceil (by decide) rm x.toBits.operand
theorem round_permitted (rm : RoundingMode) (x : T) :
    RoundPermittedL .round rm x (roundWith rm x).1 (roundWith rm x).2 :=
  clearOp .round (by decide) rm x.toBits.operand
theorem roundeven_permitted (rm : RoundingMode) (x : T) :
    RoundPermittedL .roundeven rm x (roundevenWith rm x).1 (roundevenWith rm x).2 :=
  clearOp .roundeven (by decide) rm x.toBits.operand

private theorem lrintOp_permitted (rm : RoundingMode) (o : Option (Bits X87.fmt × Bool)) :
    OnOperand (fun a => LrintPermitted rm 64 a (lrintOp rm o).1 (lrintOp rm o).2) o := by
  rcases o with _ | ⟨a, d⟩
  · trivial
  exact IEEEFloat.C.toInt_rm_permitted x87Policy (f := X87.fmt) rfl 64 (fun _ => ⟨rfl, rfl, rfl⟩) rm a

/-- `(Int64.ofBitVec r.1, r.2)` carries a property of the word `r.1`
(stated on a variable `r`, so the kernel never reduces the operation). -/
private theorem ofWord (r : BitVec 64 × Flags) (P : BitVec 64 → Flags → Prop)
    (h : P r.1 r.2) :
    P (have s := r; (Int64.ofBitVec s.1, s.2)).1.toBitVec
      (have s := r; (Int64.ofBitVec s.1, s.2)).2 := h

theorem lrint_permitted (rm : RoundingMode) (x : T) :
    LrintPermittedL rm x (lrintWith rm x).1.toBitVec (lrintWith rm x).2 :=
  ofWord _ (LrintPermittedL rm x) (lrintOp_permitted rm x.toBits.operand)

private theorem lrintOp_eq (rm : RoundingMode) (x : T) :
    lrintOp rm x.toBits.operand =
      ((fist rm 64 x.toBits).1, (fist rm 64 x.toBits).2.flags) := by
  rw [fist_eq_fistOp]
  rcases x.toBits.operand with _ | ⟨a, da⟩
  · rfl
  · exact Prod.ext rfl rfl

theorem lrintWith_eq_cvt (rm : RoundingMode) (x : T) :
    lrintWith rm x = ((Ext.cvt64With rm x).1, (Ext.cvt64With rm x).2.flags) := by
  rw [lrintWith.eq_1, Ext.cvt64With.eq_1]
  have h := lrintOp_eq rm x
  generalize lrintOp rm x.toBits.operand = o at h ⊢
  subst h
  generalize fist rm 64 x.toBits = q
  obtain ⟨a, st⟩ := q
  rfl

/-- `lrintWith` compiled: `fistp m64int`. -/
def lrintWithFast (rm : RoundingMode) (x : T) : Int64 × Flags :=
  let r := Ext.cvt64With rm x; (r.1, r.2.flags)

@[csimp] theorem lrintWith_eq_fast : @lrintWith = @lrintWithFast := by
  funext rm x; exact lrintWith_eq_cvt rm x

-- after the hook, so that they compile to `fistp m64int`
@[inherit_doc lrintWith] def lrint (a : T) : Int64 := (lrintWith .nearestEven a).1
/-- `llrintl`: as `lrintl`. -/
def llrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := lrintWith rm a
@[inherit_doc llrintWith] def llrint (a : T) : Int64 := (llrintWith .nearestEven a).1

theorem llrint_permitted (rm : RoundingMode) (x : T) :
    LrintPermittedL rm x (llrintWith rm x).1.toBitVec (llrintWith rm x).2 :=
  lrint_permitted rm x

end LongDouble
end C
end X86Float
