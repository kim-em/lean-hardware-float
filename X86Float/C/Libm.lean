/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.Basic
public import X86Float.C.Fast
public import X86Float.C.LongDouble
public import X86Float.C.Permitted
public import X86Float.C.LongDouble.Policy
public import IEEEFloat.C.LibmPermitted

open IEEEFloat

@[expose] public section

/-!
# The exactly specified C library functions on x86-64

`fmod`, `remainder`, `remquo`, `frexp`, `ldexp`, `scalbn`, `scalbln`,
`ilogb`, `logb`, `nextafter`, `nexttoward` and `fdim` (C11 7.12.6, 7.12.10
to 7.12.12, Annex F.10) for `double` and `float` (`C.Double`, `C.Single`)
and the x87 `long double` (`C.LongDouble`): the format-generic
specifications of `IEEEFloat/C/LibmSpec.lean` at this target's NaN rules
(`x86Policy`, `x87Policy`), each `…With` form with the flags it raises,
and the plain form in round to nearest.  Each `…With` form has a
`@[csimp]` hook to its integer implementation (`IEEEFloat.Fast.Libm`),
proved equal.

The choices C leaves open:

* a NaN result follows the target's arithmetic: a NaN operand is quieted
  (with invalid for a signalling one) and an invalid operation gives the
  default NaN;
* `remquo` stores the low three bits of the integral quotient, with the
  sign of `x / y`, and `0` when the result is a NaN or `y` is infinite;
* `frexp` stores `0` for an infinity or a NaN;
* `FP_ILOGB0` and `FP_ILOGBNAN` are both `INT_MIN` (`ilogbConsts`);
* `nexttoward`'s `y` is a `long double`, compared by value with `x`; when
  they are equal the result is `x`, with the sign of `y` for a zero;
* `fdim` subtracts with the target's subtraction (`subsd`, `subss`,
  `fsub`), so it raises what that raises;
* an unsupported x87 encoding (an unnormal, pseudo-infinity or pseudo-NaN)
  gives the QNaN floating-point indefinite with invalid, as the x87
  arithmetic does; as `nexttoward`'s `y` it is read as a signalling NaN
  that converts to the default NaN (`towardValue`).

The results are permitted (`IEEEFloat/C/LibmPermitted.lean`):
`C.Double.fmod_permitted` and the others.
-/

namespace X86Float
namespace C

/-- `FP_ILOGB0` and `FP_ILOGBNAN` (C11 7.12 ¶8): both `INT_MIN`, the values
the host C library (glibc on x86-64) defines. -/
def ilogbConsts : IEEEFloat.ILogbConsts := ⟨-2 ^ 31, -2 ^ 31⟩

/-- The x86 NaN rules give quiet NaNs. -/
theorem x86Policy_nan_quiet : x86Policy.nan.Quiet where
  nan1_some {f} hf a ha := by
    refine ⟨(Bits.quiet a, { invalid := a.isSNaN }), ?_, Bits.isQNaN_quiet hf ha⟩
    show NaN.propagate [a] = _
    rw [NaN.propagate_one, ha]; rfl
  nan2_some {f} hf a b h := by
    show ∃ r, NaN.propagate [a, b] = some r ∧ _
    rw [NaN.propagate_two]
    cases ha : a.isNaN
    · have hb : b.isNaN = true := by simpa [ha] using h
      exact ⟨_, by rw [hb]; rfl, Bits.isQNaN_quiet hf hb⟩
    · exact ⟨_, rfl, Bits.isQNaN_quiet hf ha⟩
  defaultNaN_isQNaN hf := (NaN.default_spec hf).1

/-- The x87 NaN rules give quiet NaNs. -/
theorem x87Policy_nan_quiet : x87Policy.nan.Quiet where
  nan1_some {f} hf a ha := by
    show ∃ r, X87.propagate [a] = some r ∧ _
    have hs := LongDouble.propagate_some_of (ops := [a]) (List.mem_singleton.mpr rfl) ha
    cases hp : X87.propagate [a] with
    | none => exact absurd hp hs
    | some r =>
      obtain ⟨h1, h2⟩ := LongDouble.propagate_eq_some hf hp
      exact ⟨r, rfl, Bits.isQNaN_of_isSNaN h1 h2⟩
  nan2_some {f} hf a b h := by
    show ∃ r, X87.propagate [a, b] = some r ∧ _
    have hs : X87.propagate [a, b] ≠ none := by
      cases ha : a.isNaN
      · have hb : b.isNaN = true := by simpa [ha] using h
        exact LongDouble.propagate_some_of (by simp) hb
      · exact LongDouble.propagate_some_of (by simp) ha
    cases hp : X87.propagate [a, b] with
    | none => exact absurd hp hs
    | some r =>
      obtain ⟨h1, h2⟩ := LongDouble.propagate_eq_some hf hp
      exact ⟨r, rfl, Bits.isQNaN_of_isSNaN h1 h2⟩
  defaultNaN_isQNaN hf := (NaN.default_spec hf).1

/-- The value `nexttoward` reads from its `long double` operand `y`: the
operand value, or for an unsupported encoding the signalling NaN
`0xFFFF 0000000000000001`, which the conversion to the result's format
turns into the default NaN with invalid. -/
def towardValue (b : LongDouble.T) : Bits X87.fmt :=
  match b.toBits.operand with
  | some (y, _) => y
  | none => Bits.ofFields true X87.fmt.maxBExp 1

open IEEEFloat.Fast


/-! ## `double` -/

namespace Double

/-- `fmod(x, y)` with its flags (C11 7.12.10.1, F.10.7.1). -/
def fmodWith (a b : T) : T × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.fmod (f := Format.binary64) x86Policy a.toBits b.toBits)
/-- `remainder(x, y)` with its flags (7.12.10.2, F.10.7.2). -/
def remainderWith (a b : T) : T × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.remainder (f := Format.binary64) x86Policy a.toBits b.toBits)
/-- `remquo(x, y, &q)` with its flags (7.12.10.3, F.10.7.3): the remainder
and `q`, the low three bits of the integral quotient with the sign of
`x / y`. -/
def remquoWith (a b : T) : (T × Flags) × Int :=
  let r := IEEEFloat.C.remquo (f := Format.binary64) x86Policy 3 a.toBits b.toBits
  (IEEEFloat.F64.lift r.1, r.2)
/-- `frexp(x, &e)` with its flags (7.12.6.4, F.10.3.4); `e` is `0` for an
infinity or a NaN. -/
def frexpWith (a : T) : (T × Flags) × Int :=
  let r := IEEEFloat.C.frexp (f := Format.binary64) x86Policy a.toBits
  (IEEEFloat.F64.lift r.1, r.2)
/-- `ldexp(x, n)` in mode `rm` with its flags (7.12.6.6, F.10.3.6). -/
def ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.scalbn (f := Format.binary64) x86Policy rm a.toBits n.toInt)
/-- `scalbn(x, n)` in mode `rm` with its flags (7.12.6.13, F.10.3.13). -/
def scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.scalbn (f := Format.binary64) x86Policy rm a.toBits n.toInt)
/-- `scalbln(x, n)` in mode `rm` with its flags, `n` a `long` (7.12.6.13). -/
def scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.scalbn (f := Format.binary64) x86Policy rm a.toBits n.toInt)
/-- `ilogb(x)` with its flags (7.12.6.5, F.10.3.5), with this target's
`FP_ILOGB0` and `FP_ILOGBNAN` (`ilogbConsts`). -/
def ilogbWith (a : T) : Int32 × Flags :=
  let r := IEEEFloat.C.ilogb (f := Format.binary64) ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
/-- `logb(x)` with its flags (7.12.6.11, F.10.3.11). -/
def logbWith (a : T) : T × Flags := IEEEFloat.F64.lift (IEEEFloat.C.logb (f := Format.binary64) x86Policy a.toBits)
/-- `nextafter(x, y)` with its flags (7.12.11.3, F.10.8.3). -/
def nextafterWith (a b : T) : T × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.nextafter (f := Format.binary64) x86Policy a.toBits b.toBits)
/-- `nexttoward(x, y)` with its flags (7.12.11.4, F.10.8.4), `y` a
`long double` read by `towardValue`. -/
def nexttowardWith (a : T) (b : LongDouble.T) : T × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.nexttoward (f := Format.binary64) x86Policy
    (NaN.convert X87.fmt Format.binary64) a.toBits (towardValue b))
/-- `fdim(x, y)` in mode `rm` with its flags (7.12.12.1, F.10.9.1): `x - y`
by `subsd` when `x > y`. -/
def fdimWith (rm : RoundingMode) (a b : T) : T × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.fdim (f := Format.binary64) x86Policy (Spec.sub x86Policy Format.binary64 rm) a.toBits b.toBits)

end Double
namespace Fast
namespace Double
open IEEEFloat.Fast

/-- `C.Double.fmodWith` in integers (`Fast.Libm.remGen`). -/
def fmodWith (a b : T) : T × Flags :=
  IEEEFloat.F64.lift (Libm.remGen (f := Format.binary64) .afterRounding (fun a b => NaN.propagate [a, b])
    (NaN.default Format.binary64) false a.toBits b.toBits)
def remainderWith (a b : T) : T × Flags :=
  IEEEFloat.F64.lift (Libm.remGen (f := Format.binary64) .afterRounding (fun a b => NaN.propagate [a, b])
    (NaN.default Format.binary64) true a.toBits b.toBits)
def remquoWith (a b : T) : (T × Flags) × Int :=
  (IEEEFloat.F64.lift (Libm.remGen (f := Format.binary64) .afterRounding (fun a b => NaN.propagate [a, b])
    (NaN.default Format.binary64) true a.toBits b.toBits),
   Libm.remquoQuot (f := Format.binary64) 3 a.toBits b.toBits)
def frexpWith (a : T) : (T × Flags) × Int :=
  let r := Libm.frexp (f := Format.binary64) .afterRounding (fun a => NaN.propagate [a]) a.toBits
  (IEEEFloat.F64.lift r.1, r.2)
def ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  IEEEFloat.F64.lift (Libm.scalbn (f := Format.binary64) .afterRounding (fun a => NaN.propagate [a]) rm a.toBits n.toInt)
def scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  IEEEFloat.F64.lift (Libm.scalbn (f := Format.binary64) .afterRounding (fun a => NaN.propagate [a]) rm a.toBits n.toInt)
def scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags :=
  IEEEFloat.F64.lift (Libm.scalbn (f := Format.binary64) .afterRounding (fun a => NaN.propagate [a]) rm a.toBits n.toInt)
def ilogbWith (a : T) : Int32 × Flags :=
  let r := Libm.ilogb (f := Format.binary64) ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
def logbWith (a : T) : T × Flags :=
  IEEEFloat.F64.lift (Libm.logb (f := Format.binary64) .afterRounding (fun a => NaN.propagate [a]) a.toBits)
def nextafterWith (a b : T) : T × Flags :=
  IEEEFloat.F64.lift (Libm.nextafter (f := Format.binary64) (fun a b => NaN.propagate [a, b]) cmpKeyB a.toBits b.toBits)
def nexttowardWith (a : T) (b : LongDouble.T) : T × Flags :=
  IEEEFloat.F64.lift (Libm.nexttoward (f := Format.binary64) (fun a => NaN.propagate [a])
    (fun a b => NaN.propagate [a, b]) (NaN.convert X87.fmt Format.binary64) a.toBits (towardValue b))
def fdimWith (rm : RoundingMode) (a b : T) : T × Flags :=
  IEEEFloat.F64.lift (Libm.fdim (f := Format.binary64) (fun a b => NaN.propagate [a, b]) cmpKeyB
    (fun x y => let r := X86Float.F64.subWith rm (IEEEFloat.F64.ofBits x) (IEEEFloat.F64.ofBits y);
      (r.1.toBits, r.2)) a.toBits b.toBits)

end Double
end Fast

namespace Double

private theorem hcmp : ∀ a b : Bits Format.binary64, cmpKeyB a b = Spec.cmp Format.binary64 a b :=
  fun a b => (cmpKeyB_eq (by decide) a b).trans (Ref.cmp_eq_spec _ a b)

@[csimp] theorem fmodWith_eq_fast : @fmodWith = @Fast.Double.fmodWith := by
  funext a b
  exact congrArg IEEEFloat.F64.lift (Libm.remGen_eq x86Policy Format.binary64 rfl rfl false a.toBits b.toBits).symm
@[csimp] theorem remainderWith_eq_fast : @remainderWith = @Fast.Double.remainderWith := by
  funext a b
  exact congrArg IEEEFloat.F64.lift (Libm.remGen_eq x86Policy Format.binary64 rfl rfl true a.toBits b.toBits).symm
@[csimp] theorem remquoWith_eq_fast : @remquoWith = @Fast.Double.remquoWith := by
  funext a b
  exact Prod.ext
    (congrArg IEEEFloat.F64.lift (Libm.remGen_eq x86Policy Format.binary64 rfl rfl true a.toBits b.toBits).symm)
    (Libm.remquoQuot_eq (f := Format.binary64) 3 a.toBits b.toBits).symm
@[csimp] theorem frexpWith_eq_fast : @frexpWith = @Fast.Double.frexpWith := by
  funext a
  exact (congrArg (fun r => (IEEEFloat.F64.lift r.1, r.2))
    (Libm.frexp_eq x86Policy Format.binary64 rfl rfl a.toBits)).symm
@[csimp] theorem ldexpWith_eq_fast : @ldexpWith = @Fast.Double.ldexpWith := by
  funext rm a n
  exact congrArg IEEEFloat.F64.lift (Libm.scalbn_eq x86Policy Format.binary64 (by decide) rfl rfl rm a.toBits _).symm
@[csimp] theorem scalbnWith_eq_fast : @scalbnWith = @Fast.Double.scalbnWith := by
  funext rm a n
  exact congrArg IEEEFloat.F64.lift (Libm.scalbn_eq x86Policy Format.binary64 (by decide) rfl rfl rm a.toBits _).symm
@[csimp] theorem scalblnWith_eq_fast : @scalblnWith = @Fast.Double.scalblnWith := by
  funext rm a n
  exact congrArg IEEEFloat.F64.lift (Libm.scalbn_eq x86Policy Format.binary64 (by decide) rfl rfl rm a.toBits _).symm
@[csimp] theorem ilogbWith_eq_fast : @ilogbWith = @Fast.Double.ilogbWith := by
  funext a
  exact (congrArg (fun r => (Int32.ofInt r.1, r.2)) (Libm.ilogb_eq (f := Format.binary64) ilogbConsts a.toBits)).symm
@[csimp] theorem logbWith_eq_fast : @logbWith = @Fast.Double.logbWith := by
  funext a
  exact congrArg IEEEFloat.F64.lift (Libm.logb_eq x86Policy Format.binary64 rfl rfl a.toBits).symm
@[csimp] theorem nextafterWith_eq_fast : @nextafterWith = @Fast.Double.nextafterWith := by
  funext a b
  exact congrArg IEEEFloat.F64.lift (Libm.nextafter_eq (f := Format.binary64) x86Policy cmpKeyB hcmp a.toBits b.toBits).symm
@[csimp] theorem nexttowardWith_eq_fast : @nexttowardWith = @Fast.Double.nexttowardWith := by
  funext a b
  exact congrArg IEEEFloat.F64.lift (Libm.nexttoward_eq x86Policy _ _ _).symm
@[csimp] theorem fdimWith_eq_fast : @fdimWith = @Fast.Double.fdimWith := by
  funext rm a b
  exact congrArg IEEEFloat.F64.lift (Libm.fdim_eq (f := Format.binary64) x86Policy cmpKeyB hcmp _ _ (fun _ _ => rfl) a.toBits b.toBits).symm

/-- `fmod(x, y)` (7.12.10.1). -/
def fmod (a b : T) : T := (fmodWith a b).1
/-- `remainder(x, y)` (7.12.10.2). -/
def remainder (a b : T) : T := (remainderWith a b).1
/-- `remquo(x, y, &q)` (7.12.10.3): the remainder and `q`. -/
def remquo (a b : T) : T × Int := let r := remquoWith a b; (r.1.1, r.2)
/-- `frexp(x, &e)` (7.12.6.4): the fraction and `e`. -/
def frexp (a : T) : T × Int := let r := frexpWith a; (r.1.1, r.2)
/-- `ldexp(x, n)` (7.12.6.6). -/
def ldexp (a : T) (n : Int32) : T := (ldexpWith .nearestEven a n).1
/-- `scalbn(x, n)` (7.12.6.13). -/
def scalbn (a : T) (n : Int32) : T := (scalbnWith .nearestEven a n).1
/-- `scalbln(x, n)` (7.12.6.13). -/
def scalbln (a : T) (n : Int64) : T := (scalblnWith .nearestEven a n).1
/-- `ilogb(x)` (7.12.6.5). -/
def ilogb (a : T) : Int32 := (ilogbWith a).1
/-- `logb(x)` (7.12.6.11). -/
def logb (a : T) : T := (logbWith a).1
/-- `nextafter(x, y)` (7.12.11.3). -/
def nextafter (a b : T) : T := (nextafterWith a b).1
/-- `nexttoward(x, y)` (7.12.11.4), `y` a `long double`. -/
def nexttoward (a : T) (b : LongDouble.T) : T := (nexttowardWith a b).1
/-- `fdim(x, y)` (7.12.12.1). -/
def fdim (a b : T) : T := (fdimWith .nearestEven a b).1

/-! ### The results are permitted -/

private theorem hf : Format.binary64.WF := by decide

theorem fmod_permitted (a b : T) :
    IEEEFloat.C.FmodPermitted (f := Format.binary64) a.toBits b.toBits (fmod a b).toBits :=
  IEEEFloat.C.fmod_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem remainder_permitted (a b : T) :
    IEEEFloat.C.RemainderPermitted (f := Format.binary64) a.toBits b.toBits (remainder a b).toBits :=
  IEEEFloat.C.remainder_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem remquo_permitted (a b : T) :
    IEEEFloat.C.RemquoPermitted (f := Format.binary64) a.toBits b.toBits (remquo a b).1.toBits (remquo a b).2 :=
  IEEEFloat.C.remquo_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem frexp_permitted (a : T) :
    IEEEFloat.C.FrexpPermitted (f := Format.binary64) a.toBits (frexp a).1.toBits (frexp a).2 :=
  IEEEFloat.C.frexp_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _
theorem ldexp_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary64) a.toBits n.toInt (ldexp a n).toBits :=
  IEEEFloat.C.scalbn_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem scalbn_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary64) a.toBits n.toInt (scalbn a n).toBits :=
  IEEEFloat.C.scalbn_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem scalbln_permitted (a : T) (n : Int64) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary64) a.toBits n.toInt (scalbln a n).toBits :=
  IEEEFloat.C.scalbn_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem logb_permitted (a : T) : IEEEFloat.C.LogbPermitted (f := Format.binary64) a.toBits (logb a).toBits :=
  IEEEFloat.C.logb_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _
theorem nextafter_permitted (a b : T) :
    IEEEFloat.C.NextafterPermitted (f := Format.binary64) a.toBits b.toBits (nextafter a b).toBits :=
  IEEEFloat.C.nextafter_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet hf _ _
theorem ilogb_permitted (a : T) :
    IEEEFloat.C.IlogbPermitted (f := Format.binary64) a.toBits (ilogb a).toInt :=
  IEEEFloat.C.ilogb_int32_permitted ilogbConsts (Or.inl rfl) (Or.inr rfl) hf (by decide) _
/-- `nexttoward` with the value it reads from `y` (`towardValue`, the
operand value of a supported encoding). -/
theorem nexttoward_permitted (a : T) (b : LongDouble.T) :
    IEEEFloat.C.NexttowardPermitted (f := Format.binary64) a.toBits (towardValue b) (nexttoward a b).toBits := by
  have key : ∀ y : Bits X87.fmt, IEEEFloat.C.NexttowardPermitted (f := Format.binary64) a.toBits y
      (IEEEFloat.F64.ofBits (IEEEFloat.C.nexttoward x86Policy (NaN.convert X87.fmt Format.binary64)
        a.toBits y).1).toBits := fun y =>
    IEEEFloat.C.nexttoward_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet hf _
      (fun y _ => NaN.convert_isNaN X87.fmt Format.binary64 hf y) _ _
  exact key (towardValue b)
theorem fdim_permitted (a b : T) :
    IEEEFloat.C.FdimPermitted (f := Format.binary64) a.toBits b.toBits (fdim a b).toBits :=
  IEEEFloat.C.fdim_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet hf _
    (fun x y hx hy hc => IEEEFloat.C.sub_gt x86Policy x86Policy_sameRounding x86Policy_nan_lawful hf
      x y hx hy hc) _ _

end Double

/-! ## `float` -/

namespace Single

/-- `fmod(x, y)` with its flags (C11 7.12.10.1, F.10.7.1). -/
def fmodWith (a b : T) : T × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.fmod (f := Format.binary32) x86Policy a.toBits b.toBits)
/-- `remainder(x, y)` with its flags (7.12.10.2, F.10.7.2). -/
def remainderWith (a b : T) : T × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.remainder (f := Format.binary32) x86Policy a.toBits b.toBits)
/-- `remquo(x, y, &q)` with its flags (7.12.10.3, F.10.7.3): the remainder
and `q`, the low three bits of the integral quotient with the sign of
`x / y`. -/
def remquoWith (a b : T) : (T × Flags) × Int :=
  let r := IEEEFloat.C.remquo (f := Format.binary32) x86Policy 3 a.toBits b.toBits
  (IEEEFloat.F32.lift r.1, r.2)
/-- `frexp(x, &e)` with its flags (7.12.6.4, F.10.3.4); `e` is `0` for an
infinity or a NaN. -/
def frexpWith (a : T) : (T × Flags) × Int :=
  let r := IEEEFloat.C.frexp (f := Format.binary32) x86Policy a.toBits
  (IEEEFloat.F32.lift r.1, r.2)
/-- `ldexp(x, n)` in mode `rm` with its flags (7.12.6.6, F.10.3.6). -/
def ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.scalbn (f := Format.binary32) x86Policy rm a.toBits n.toInt)
/-- `scalbn(x, n)` in mode `rm` with its flags (7.12.6.13, F.10.3.13). -/
def scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.scalbn (f := Format.binary32) x86Policy rm a.toBits n.toInt)
/-- `scalbln(x, n)` in mode `rm` with its flags, `n` a `long` (7.12.6.13). -/
def scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.scalbn (f := Format.binary32) x86Policy rm a.toBits n.toInt)
/-- `ilogb(x)` with its flags (7.12.6.5, F.10.3.5), with this target's
`FP_ILOGB0` and `FP_ILOGBNAN` (`ilogbConsts`). -/
def ilogbWith (a : T) : Int32 × Flags :=
  let r := IEEEFloat.C.ilogb (f := Format.binary32) ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
/-- `logb(x)` with its flags (7.12.6.11, F.10.3.11). -/
def logbWith (a : T) : T × Flags := IEEEFloat.F32.lift (IEEEFloat.C.logb (f := Format.binary32) x86Policy a.toBits)
/-- `nextafter(x, y)` with its flags (7.12.11.3, F.10.8.3). -/
def nextafterWith (a b : T) : T × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.nextafter (f := Format.binary32) x86Policy a.toBits b.toBits)
/-- `nexttoward(x, y)` with its flags (7.12.11.4, F.10.8.4), `y` a
`long double` read by `towardValue`. -/
def nexttowardWith (a : T) (b : LongDouble.T) : T × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.nexttoward (f := Format.binary32) x86Policy
    (NaN.convert X87.fmt Format.binary32) a.toBits (towardValue b))
/-- `fdim(x, y)` in mode `rm` with its flags (7.12.12.1, F.10.9.1): `x - y`
by `subsd` when `x > y`. -/
def fdimWith (rm : RoundingMode) (a b : T) : T × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.fdim (f := Format.binary32) x86Policy (Spec.sub x86Policy Format.binary32 rm) a.toBits b.toBits)

end Single
namespace Fast
namespace Single
open IEEEFloat.Fast

/-- `C.Single.fmodWith` in integers (`Fast.Libm.remGen`). -/
def fmodWith (a b : T) : T × Flags :=
  IEEEFloat.F32.lift (Libm.remGen (f := Format.binary32) .afterRounding (fun a b => NaN.propagate [a, b])
    (NaN.default Format.binary32) false a.toBits b.toBits)
def remainderWith (a b : T) : T × Flags :=
  IEEEFloat.F32.lift (Libm.remGen (f := Format.binary32) .afterRounding (fun a b => NaN.propagate [a, b])
    (NaN.default Format.binary32) true a.toBits b.toBits)
def remquoWith (a b : T) : (T × Flags) × Int :=
  (IEEEFloat.F32.lift (Libm.remGen (f := Format.binary32) .afterRounding (fun a b => NaN.propagate [a, b])
    (NaN.default Format.binary32) true a.toBits b.toBits),
   Libm.remquoQuot (f := Format.binary32) 3 a.toBits b.toBits)
def frexpWith (a : T) : (T × Flags) × Int :=
  let r := Libm.frexp (f := Format.binary32) .afterRounding (fun a => NaN.propagate [a]) a.toBits
  (IEEEFloat.F32.lift r.1, r.2)
def ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  IEEEFloat.F32.lift (Libm.scalbn (f := Format.binary32) .afterRounding (fun a => NaN.propagate [a]) rm a.toBits n.toInt)
def scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  IEEEFloat.F32.lift (Libm.scalbn (f := Format.binary32) .afterRounding (fun a => NaN.propagate [a]) rm a.toBits n.toInt)
def scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags :=
  IEEEFloat.F32.lift (Libm.scalbn (f := Format.binary32) .afterRounding (fun a => NaN.propagate [a]) rm a.toBits n.toInt)
def ilogbWith (a : T) : Int32 × Flags :=
  let r := Libm.ilogb (f := Format.binary32) ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
def logbWith (a : T) : T × Flags :=
  IEEEFloat.F32.lift (Libm.logb (f := Format.binary32) .afterRounding (fun a => NaN.propagate [a]) a.toBits)
def nextafterWith (a b : T) : T × Flags :=
  IEEEFloat.F32.lift (Libm.nextafter (f := Format.binary32) (fun a b => NaN.propagate [a, b]) cmpKeyB a.toBits b.toBits)
def nexttowardWith (a : T) (b : LongDouble.T) : T × Flags :=
  IEEEFloat.F32.lift (Libm.nexttoward (f := Format.binary32) (fun a => NaN.propagate [a])
    (fun a b => NaN.propagate [a, b]) (NaN.convert X87.fmt Format.binary32) a.toBits (towardValue b))
def fdimWith (rm : RoundingMode) (a b : T) : T × Flags :=
  IEEEFloat.F32.lift (Libm.fdim (f := Format.binary32) (fun a b => NaN.propagate [a, b]) cmpKeyB
    (fun x y => let r := X86Float.F32.subWith rm (IEEEFloat.F32.ofBits x) (IEEEFloat.F32.ofBits y);
      (r.1.toBits, r.2)) a.toBits b.toBits)

end Single
end Fast

namespace Single

private theorem hcmp : ∀ a b : Bits Format.binary32, cmpKeyB a b = Spec.cmp Format.binary32 a b :=
  fun a b => (cmpKeyB_eq (by decide) a b).trans (Ref.cmp_eq_spec _ a b)

@[csimp] theorem fmodWith_eq_fast : @fmodWith = @Fast.Single.fmodWith := by
  funext a b
  exact congrArg IEEEFloat.F32.lift (Libm.remGen_eq x86Policy Format.binary32 rfl rfl false a.toBits b.toBits).symm
@[csimp] theorem remainderWith_eq_fast : @remainderWith = @Fast.Single.remainderWith := by
  funext a b
  exact congrArg IEEEFloat.F32.lift (Libm.remGen_eq x86Policy Format.binary32 rfl rfl true a.toBits b.toBits).symm
@[csimp] theorem remquoWith_eq_fast : @remquoWith = @Fast.Single.remquoWith := by
  funext a b
  exact Prod.ext
    (congrArg IEEEFloat.F32.lift (Libm.remGen_eq x86Policy Format.binary32 rfl rfl true a.toBits b.toBits).symm)
    (Libm.remquoQuot_eq (f := Format.binary32) 3 a.toBits b.toBits).symm
@[csimp] theorem frexpWith_eq_fast : @frexpWith = @Fast.Single.frexpWith := by
  funext a
  exact (congrArg (fun r => (IEEEFloat.F32.lift r.1, r.2))
    (Libm.frexp_eq x86Policy Format.binary32 rfl rfl a.toBits)).symm
@[csimp] theorem ldexpWith_eq_fast : @ldexpWith = @Fast.Single.ldexpWith := by
  funext rm a n
  exact congrArg IEEEFloat.F32.lift (Libm.scalbn_eq x86Policy Format.binary32 (by decide) rfl rfl rm a.toBits _).symm
@[csimp] theorem scalbnWith_eq_fast : @scalbnWith = @Fast.Single.scalbnWith := by
  funext rm a n
  exact congrArg IEEEFloat.F32.lift (Libm.scalbn_eq x86Policy Format.binary32 (by decide) rfl rfl rm a.toBits _).symm
@[csimp] theorem scalblnWith_eq_fast : @scalblnWith = @Fast.Single.scalblnWith := by
  funext rm a n
  exact congrArg IEEEFloat.F32.lift (Libm.scalbn_eq x86Policy Format.binary32 (by decide) rfl rfl rm a.toBits _).symm
@[csimp] theorem ilogbWith_eq_fast : @ilogbWith = @Fast.Single.ilogbWith := by
  funext a
  exact (congrArg (fun r => (Int32.ofInt r.1, r.2)) (Libm.ilogb_eq (f := Format.binary32) ilogbConsts a.toBits)).symm
@[csimp] theorem logbWith_eq_fast : @logbWith = @Fast.Single.logbWith := by
  funext a
  exact congrArg IEEEFloat.F32.lift (Libm.logb_eq x86Policy Format.binary32 rfl rfl a.toBits).symm
@[csimp] theorem nextafterWith_eq_fast : @nextafterWith = @Fast.Single.nextafterWith := by
  funext a b
  exact congrArg IEEEFloat.F32.lift (Libm.nextafter_eq (f := Format.binary32) x86Policy cmpKeyB hcmp a.toBits b.toBits).symm
@[csimp] theorem nexttowardWith_eq_fast : @nexttowardWith = @Fast.Single.nexttowardWith := by
  funext a b
  exact congrArg IEEEFloat.F32.lift (Libm.nexttoward_eq x86Policy _ _ _).symm
@[csimp] theorem fdimWith_eq_fast : @fdimWith = @Fast.Single.fdimWith := by
  funext rm a b
  exact congrArg IEEEFloat.F32.lift (Libm.fdim_eq (f := Format.binary32) x86Policy cmpKeyB hcmp _ _ (fun _ _ => rfl) a.toBits b.toBits).symm

/-- `fmod(x, y)` (7.12.10.1). -/
def fmod (a b : T) : T := (fmodWith a b).1
/-- `remainder(x, y)` (7.12.10.2). -/
def remainder (a b : T) : T := (remainderWith a b).1
/-- `remquo(x, y, &q)` (7.12.10.3): the remainder and `q`. -/
def remquo (a b : T) : T × Int := let r := remquoWith a b; (r.1.1, r.2)
/-- `frexp(x, &e)` (7.12.6.4): the fraction and `e`. -/
def frexp (a : T) : T × Int := let r := frexpWith a; (r.1.1, r.2)
/-- `ldexp(x, n)` (7.12.6.6). -/
def ldexp (a : T) (n : Int32) : T := (ldexpWith .nearestEven a n).1
/-- `scalbn(x, n)` (7.12.6.13). -/
def scalbn (a : T) (n : Int32) : T := (scalbnWith .nearestEven a n).1
/-- `scalbln(x, n)` (7.12.6.13). -/
def scalbln (a : T) (n : Int64) : T := (scalblnWith .nearestEven a n).1
/-- `ilogb(x)` (7.12.6.5). -/
def ilogb (a : T) : Int32 := (ilogbWith a).1
/-- `logb(x)` (7.12.6.11). -/
def logb (a : T) : T := (logbWith a).1
/-- `nextafter(x, y)` (7.12.11.3). -/
def nextafter (a b : T) : T := (nextafterWith a b).1
/-- `nexttoward(x, y)` (7.12.11.4), `y` a `long double`. -/
def nexttoward (a : T) (b : LongDouble.T) : T := (nexttowardWith a b).1
/-- `fdim(x, y)` (7.12.12.1). -/
def fdim (a b : T) : T := (fdimWith .nearestEven a b).1

/-! ### The results are permitted -/

private theorem hf : Format.binary32.WF := by decide

theorem fmod_permitted (a b : T) :
    IEEEFloat.C.FmodPermitted (f := Format.binary32) a.toBits b.toBits (fmod a b).toBits :=
  IEEEFloat.C.fmod_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem remainder_permitted (a b : T) :
    IEEEFloat.C.RemainderPermitted (f := Format.binary32) a.toBits b.toBits (remainder a b).toBits :=
  IEEEFloat.C.remainder_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem remquo_permitted (a b : T) :
    IEEEFloat.C.RemquoPermitted (f := Format.binary32) a.toBits b.toBits (remquo a b).1.toBits (remquo a b).2 :=
  IEEEFloat.C.remquo_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem frexp_permitted (a : T) :
    IEEEFloat.C.FrexpPermitted (f := Format.binary32) a.toBits (frexp a).1.toBits (frexp a).2 :=
  IEEEFloat.C.frexp_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _
theorem ldexp_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary32) a.toBits n.toInt (ldexp a n).toBits :=
  IEEEFloat.C.scalbn_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem scalbn_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary32) a.toBits n.toInt (scalbn a n).toBits :=
  IEEEFloat.C.scalbn_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem scalbln_permitted (a : T) (n : Int64) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary32) a.toBits n.toInt (scalbln a n).toBits :=
  IEEEFloat.C.scalbn_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _ _
theorem logb_permitted (a : T) : IEEEFloat.C.LogbPermitted (f := Format.binary32) a.toBits (logb a).toBits :=
  IEEEFloat.C.logb_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet (fun _ => rfl) hf _
theorem nextafter_permitted (a b : T) :
    IEEEFloat.C.NextafterPermitted (f := Format.binary32) a.toBits b.toBits (nextafter a b).toBits :=
  IEEEFloat.C.nextafter_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet hf _ _
theorem ilogb_permitted (a : T) :
    IEEEFloat.C.IlogbPermitted (f := Format.binary32) a.toBits (ilogb a).toInt :=
  IEEEFloat.C.ilogb_int32_permitted ilogbConsts (Or.inl rfl) (Or.inr rfl) hf (by decide) _
/-- `nexttoward` with the value it reads from `y` (`towardValue`, the
operand value of a supported encoding). -/
theorem nexttoward_permitted (a : T) (b : LongDouble.T) :
    IEEEFloat.C.NexttowardPermitted (f := Format.binary32) a.toBits (towardValue b) (nexttoward a b).toBits := by
  have key : ∀ y : Bits X87.fmt, IEEEFloat.C.NexttowardPermitted (f := Format.binary32) a.toBits y
      (IEEEFloat.F32.ofBits (IEEEFloat.C.nexttoward x86Policy (NaN.convert X87.fmt Format.binary32)
        a.toBits y).1).toBits := fun y =>
    IEEEFloat.C.nexttoward_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet hf _
      (fun y _ => NaN.convert_isNaN X87.fmt Format.binary32 hf y) _ _
  exact key (towardValue b)
theorem fdim_permitted (a b : T) :
    IEEEFloat.C.FdimPermitted (f := Format.binary32) a.toBits b.toBits (fdim a b).toBits :=
  IEEEFloat.C.fdim_permitted x86Policy x86Policy_nan_lawful x86Policy_nan_quiet hf _
    (fun x y hx hy hc => IEEEFloat.C.sub_gt x86Policy x86Policy_sameRounding x86Policy_nan_lawful hf
      x y hx hy hc) _ _

end Single


/-! ## `long double` (x87) -/

namespace LongDouble
open X87

/-- Is the encoding supported (`XBits.operand` is not `none`)? -/
def supp (a : T) : Bool := a.toBits.operand.isSome

/-- The operand value of a supported encoding (the indefinite for an
unsupported one, which the functions below do not read). -/
def val (a : T) : Bits X87.fmt := (a.toBits.operand.map Prod.fst).getD (NaN.default X87.fmt)

/-- A result on encodings as a `long double`. -/
def ext (r : Bits X87.fmt × Flags) : T × Flags := (X87.Ext.ofBits (ofCanon r.1), r.2)

/-- The result for an unsupported operand: the QNaN floating-point
indefinite, with invalid. -/
def unsupported : T × Flags := (X87.Ext.ofBits indefinite, { invalid := true })

/-- `fmodl(x, y)` with its flags (C11 7.12.10.1, F.10.7.1). -/
def fmodWith (a b : T) : T × Flags :=
  if supp a && supp b then ext (IEEEFloat.C.fmod x87Policy (val a) (val b)) else unsupported
/-- `remainderl(x, y)` with its flags (7.12.10.2, F.10.7.2). -/
def remainderWith (a b : T) : T × Flags :=
  if supp a && supp b then ext (IEEEFloat.C.remainder x87Policy (val a) (val b)) else unsupported
/-- `remquol(x, y, &q)` with its flags (7.12.10.3, F.10.7.3). -/
def remquoWith (a b : T) : (T × Flags) × Int :=
  if supp a && supp b then
    (ext (IEEEFloat.C.remquo x87Policy 3 (val a) (val b)).1,
      (IEEEFloat.C.remquo x87Policy 3 (val a) (val b)).2)
  else (unsupported, 0)
/-- `frexpl(x, &e)` with its flags (7.12.6.4, F.10.3.4). -/
def frexpWith (a : T) : (T × Flags) × Int :=
  if supp a then (ext (IEEEFloat.C.frexp x87Policy (val a)).1, (IEEEFloat.C.frexp x87Policy (val a)).2)
  else (unsupported, 0)
/-- `ldexpl(x, n)` in mode `rm` with its flags (7.12.6.6, F.10.3.6). -/
def ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  if supp a then ext (IEEEFloat.C.scalbn x87Policy rm (val a) n.toInt) else unsupported
/-- `scalbnl(x, n)` in mode `rm` with its flags (7.12.6.13, F.10.3.13). -/
def scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  if supp a then ext (IEEEFloat.C.scalbn x87Policy rm (val a) n.toInt) else unsupported
/-- `scalblnl(x, n)` in mode `rm` with its flags (7.12.6.13). -/
def scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags :=
  if supp a then ext (IEEEFloat.C.scalbn x87Policy rm (val a) n.toInt) else unsupported
/-- `ilogbl(x)` with its flags (7.12.6.5, F.10.3.5); an unsupported `x` is
read as a NaN. -/
def ilogbWith (a : T) : Int32 × Flags :=
  if supp a then
    (Int32.ofInt (IEEEFloat.C.ilogb ilogbConsts (val a)).1, (IEEEFloat.C.ilogb ilogbConsts (val a)).2)
  else (Int32.ofInt ilogbConsts.ilogbNaN, { invalid := true })
/-- `logbl(x)` with its flags (7.12.6.11, F.10.3.11). -/
def logbWith (a : T) : T × Flags :=
  if supp a then ext (IEEEFloat.C.logb x87Policy (val a)) else unsupported
/-- `nextafterl(x, y)` with its flags (7.12.11.3, F.10.8.3). -/
def nextafterWith (a b : T) : T × Flags :=
  if supp a && supp b then ext (IEEEFloat.C.nextafter x87Policy (val a) (val b)) else unsupported
/-- `fdiml(x, y)` in mode `rm` with its flags (7.12.12.1, F.10.9.1): `x - y`
by `fsub` when `x > y`. -/
def fdimWith (rm : RoundingMode) (a b : T) : T × Flags :=
  if supp a && supp b then
    ext (IEEEFloat.C.fdim x87Policy (Spec.sub x87Policy X87.fmt rm) (val a) (val b))
  else unsupported

/-! ### The integer implementations -/

/-- `fsub` on two operand values, as encodings. -/
def subX87 (rm : RoundingMode) (x y : Bits X87.fmt) : Bits X87.fmt × Flags :=
  let r := X87.Ext.subWith rm (X87.Ext.ofBits (ofCanon x)) (X87.Ext.ofBits (ofCanon y))
  (r.1.toBits.dropJ, r.2.flags)

theorem subX87_eq (rm : RoundingMode) (x y : Bits X87.fmt) :
    subX87 rm x y = Spec.sub x87Policy X87.fmt rm x y := by
  have h1 : X87.Ext.subWith rm (X87.Ext.ofBits (ofCanon x)) (X87.Ext.ofBits (ofCanon y)) =
      X87.Ext.lift (arith2 (Spec.sub x87Policy X87.fmt rm) (· - ·) (reg (ofCanon x))
        (reg (ofCanon y))) := by
    show X87.Ext.lift (arithReg .sub rm (X87.Ext.ofBits (ofCanon x)).toBits
      (X87.Ext.ofBits (ofCanon y)).toBits) = _
    rw [X87.Ext.toBits_ofBits, X87.Ext.toBits_ofBits]; rfl
  dsimp only [subX87]
  rw [h1, X87.Fast.reg_ofCanon, X87.Fast.reg_ofCanon, Consumer.arith2_some]
  simp only [X87.Ext.lift, X87.Ext.toBits_ofBits, X87.ofCanon, XBits.ofCanon_dropJ, markDE, Bool.or_false,
    Bool.false_and, Bool.false_eq_true, ite_false]

def fmodWithFast (a b : T) : T × Flags :=
  if supp a && supp b then ext (Libm.remGen .afterRounding (fun a b => X87.propagate [a, b])
    (NaN.default X87.fmt) false (val a) (val b)) else unsupported
def remainderWithFast (a b : T) : T × Flags :=
  if supp a && supp b then ext (Libm.remGen .afterRounding (fun a b => X87.propagate [a, b])
    (NaN.default X87.fmt) true (val a) (val b)) else unsupported
def remquoWithFast (a b : T) : (T × Flags) × Int :=
  if supp a && supp b then
    (ext (Libm.remGen .afterRounding (fun a b => X87.propagate [a, b])
      (NaN.default X87.fmt) true (val a) (val b)), Libm.remquoQuot 3 (val a) (val b))
  else (unsupported, 0)
def frexpWithFast (a : T) : (T × Flags) × Int :=
  if supp a then
    let r := Libm.frexp .afterRounding (fun a => X87.propagate [a]) (val a)
    (ext r.1, r.2)
  else (unsupported, 0)
def ldexpWithFast (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  if supp a then ext (Libm.scalbn .afterRounding (fun a => X87.propagate [a]) rm (val a) n.toInt)
  else unsupported
def scalbnWithFast (rm : RoundingMode) (a : T) (n : Int32) : T × Flags :=
  if supp a then ext (Libm.scalbn .afterRounding (fun a => X87.propagate [a]) rm (val a) n.toInt)
  else unsupported
def scalblnWithFast (rm : RoundingMode) (a : T) (n : Int64) : T × Flags :=
  if supp a then ext (Libm.scalbn .afterRounding (fun a => X87.propagate [a]) rm (val a) n.toInt)
  else unsupported
def ilogbWithFast (a : T) : Int32 × Flags :=
  if supp a then
    let r := Libm.ilogb ilogbConsts (val a)
    (Int32.ofInt r.1, r.2)
  else (Int32.ofInt ilogbConsts.ilogbNaN, { invalid := true })
def logbWithFast (a : T) : T × Flags :=
  if supp a then ext (Libm.logb .afterRounding (fun a => X87.propagate [a]) (val a)) else unsupported
def nextafterWithFast (a b : T) : T × Flags :=
  if supp a && supp b then
    ext (Libm.nextafter (fun a b => X87.propagate [a, b]) cmpKeyB (val a) (val b))
  else unsupported
def fdimWithFast (rm : RoundingMode) (a b : T) : T × Flags :=
  if supp a && supp b then
    ext (Libm.fdim (fun a b => X87.propagate [a, b]) cmpKeyB (subX87 rm) (val a) (val b))
  else unsupported

private theorem hcmp : ∀ a b : Bits X87.fmt, cmpKeyB a b = Spec.cmp X87.fmt a b :=
  fun a b => (cmpKeyB_eq (by decide) a b).trans (Ref.cmp_eq_spec _ a b)

@[csimp] theorem fmodWith_eq_fast : @fmodWith = @fmodWithFast := by
  funext a b; unfold fmodWith fmodWithFast IEEEFloat.C.fmod
  rw [← Libm.remGen_eq x87Policy X87.fmt rfl rfl]; rfl
@[csimp] theorem remainderWith_eq_fast : @remainderWith = @remainderWithFast := by
  funext a b; unfold remainderWith remainderWithFast IEEEFloat.C.remainder
  rw [← Libm.remGen_eq x87Policy X87.fmt rfl rfl]; rfl
@[csimp] theorem remquoWith_eq_fast : @remquoWith = @remquoWithFast := by
  funext a b; unfold remquoWith remquoWithFast IEEEFloat.C.remquo IEEEFloat.C.remainder
  rw [← Libm.remGen_eq x87Policy X87.fmt rfl rfl, ← Libm.remquoQuot_eq]; rfl
@[csimp] theorem frexpWith_eq_fast : @frexpWith = @frexpWithFast := by
  funext a; unfold frexpWith frexpWithFast
  rw [← Libm.frexp_eq x87Policy X87.fmt rfl rfl]; rfl
@[csimp] theorem ldexpWith_eq_fast : @ldexpWith = @ldexpWithFast := by
  funext rm a n; unfold ldexpWith ldexpWithFast
  rw [← Libm.scalbn_eq x87Policy X87.fmt Format.x87_wf rfl rfl]; rfl
@[csimp] theorem scalbnWith_eq_fast : @scalbnWith = @scalbnWithFast := by
  funext rm a n; unfold scalbnWith scalbnWithFast
  rw [← Libm.scalbn_eq x87Policy X87.fmt Format.x87_wf rfl rfl]; rfl
@[csimp] theorem scalblnWith_eq_fast : @scalblnWith = @scalblnWithFast := by
  funext rm a n; unfold scalblnWith scalblnWithFast
  rw [← Libm.scalbn_eq x87Policy X87.fmt Format.x87_wf rfl rfl]; rfl
@[csimp] theorem ilogbWith_eq_fast : @ilogbWith = @ilogbWithFast := by
  funext a; unfold ilogbWith ilogbWithFast
  rw [← Libm.ilogb_eq]
@[csimp] theorem logbWith_eq_fast : @logbWith = @logbWithFast := by
  funext a; unfold logbWith logbWithFast
  rw [← Libm.logb_eq x87Policy X87.fmt rfl rfl]; rfl
@[csimp] theorem nextafterWith_eq_fast : @nextafterWith = @nextafterWithFast := by
  funext a b; unfold nextafterWith nextafterWithFast
  rw [← Libm.nextafter_eq x87Policy cmpKeyB hcmp]; rfl
@[csimp] theorem fdimWith_eq_fast : @fdimWith = @fdimWithFast := by
  funext rm a b; unfold fdimWith fdimWithFast
  rw [← Libm.fdim_eq x87Policy cmpKeyB hcmp _ _ (subX87_eq rm)]; rfl

/-- `nexttowardl(x, y)` with its flags (7.12.11.4): `nextafterl`, both
operands being `long double`. -/
def nexttowardWith (a b : T) : T × Flags := nextafterWith a b

/-- `fmodl(x, y)` (7.12.10.1). -/
def fmod (a b : T) : T :=
  if supp a && supp b then X87.Ext.ofBits (ofCanon (IEEEFloat.C.fmod x87Policy (val a) (val b)).1) else X87.Ext.ofBits indefinite
/-- `remainderl(x, y)` (7.12.10.2). -/
def remainder (a b : T) : T :=
  if supp a && supp b then X87.Ext.ofBits (ofCanon (IEEEFloat.C.remainder x87Policy (val a) (val b)).1) else X87.Ext.ofBits indefinite
/-- `ldexpl(x, n)` (7.12.6.6). -/
def ldexp (a : T) (n : Int32) : T :=
  if supp a then X87.Ext.ofBits (ofCanon (IEEEFloat.C.scalbn x87Policy .nearestEven (val a) n.toInt).1) else X87.Ext.ofBits indefinite
/-- `scalbnl(x, n)` (7.12.6.13). -/
def scalbn (a : T) (n : Int32) : T :=
  if supp a then X87.Ext.ofBits (ofCanon (IEEEFloat.C.scalbn x87Policy .nearestEven (val a) n.toInt).1) else X87.Ext.ofBits indefinite
/-- `scalblnl(x, n)` (7.12.6.13). -/
def scalbln (a : T) (n : Int64) : T :=
  if supp a then X87.Ext.ofBits (ofCanon (IEEEFloat.C.scalbn x87Policy .nearestEven (val a) n.toInt).1) else X87.Ext.ofBits indefinite
/-- `logbl(x)` (7.12.6.11). -/
def logb (a : T) : T :=
  if supp a then X87.Ext.ofBits (ofCanon (IEEEFloat.C.logb x87Policy (val a)).1) else X87.Ext.ofBits indefinite
/-- `nextafterl(x, y)` (7.12.11.3). -/
def nextafter (a b : T) : T :=
  if supp a && supp b then X87.Ext.ofBits (ofCanon (IEEEFloat.C.nextafter x87Policy (val a) (val b)).1) else X87.Ext.ofBits indefinite
/-- `fdiml(x, y)` (7.12.12.1). -/
def fdim (a b : T) : T :=
  if supp a && supp b then X87.Ext.ofBits (ofCanon (IEEEFloat.C.fdim x87Policy (Spec.sub x87Policy X87.fmt .nearestEven) (val a) (val b)).1) else X87.Ext.ofBits indefinite
/-- `remquol(x, y, &q)` (7.12.10.3): the remainder and `q`. -/
def remquo (a b : T) : T × Int :=
  if supp a && supp b then
    (X87.Ext.ofBits (ofCanon (IEEEFloat.C.remainder x87Policy (val a) (val b)).1),
      IEEEFloat.C.remquoQuot 3 (val a) (val b))
  else (X87.Ext.ofBits indefinite, 0)
/-- `frexpl(x, &e)` (7.12.6.4): the fraction and `e`. -/
def frexp (a : T) : T × Int :=
  if supp a then
    (X87.Ext.ofBits (ofCanon (IEEEFloat.C.frexp x87Policy (val a)).1.1), (IEEEFloat.C.frexp x87Policy (val a)).2)
  else (X87.Ext.ofBits indefinite, 0)
/-- `ilogbl(x)` (7.12.6.5). -/
def ilogb (a : T) : Int32 :=
  if supp a then Int32.ofInt (IEEEFloat.C.ilogb ilogbConsts (val a)).1 else Int32.ofInt ilogbConsts.ilogbNaN

def fmodFast (a b : T) : T :=
  if supp a && supp b then X87.Ext.ofBits (ofCanon (Libm.remGen .afterRounding (fun a b => X87.propagate [a, b]) (NaN.default X87.fmt) false (val a) (val b)).1) else X87.Ext.ofBits indefinite
def remainderFast (a b : T) : T :=
  if supp a && supp b then X87.Ext.ofBits (ofCanon (Libm.remGen .afterRounding (fun a b => X87.propagate [a, b]) (NaN.default X87.fmt) true (val a) (val b)).1) else X87.Ext.ofBits indefinite
def ldexpFast (a : T) (n : Int32) : T :=
  if supp a then X87.Ext.ofBits (ofCanon (Libm.scalbn .afterRounding (fun a => X87.propagate [a]) .nearestEven (val a) n.toInt).1) else X87.Ext.ofBits indefinite
def scalbnFast (a : T) (n : Int32) : T :=
  if supp a then X87.Ext.ofBits (ofCanon (Libm.scalbn .afterRounding (fun a => X87.propagate [a]) .nearestEven (val a) n.toInt).1) else X87.Ext.ofBits indefinite
def scalblnFast (a : T) (n : Int64) : T :=
  if supp a then X87.Ext.ofBits (ofCanon (Libm.scalbn .afterRounding (fun a => X87.propagate [a]) .nearestEven (val a) n.toInt).1) else X87.Ext.ofBits indefinite
def logbFast (a : T) : T :=
  if supp a then X87.Ext.ofBits (ofCanon (Libm.logb .afterRounding (fun a => X87.propagate [a]) (val a)).1) else X87.Ext.ofBits indefinite
def nextafterFast (a b : T) : T :=
  if supp a && supp b then X87.Ext.ofBits (ofCanon (Libm.nextafter (fun a b => X87.propagate [a, b]) cmpKeyB (val a) (val b)).1) else X87.Ext.ofBits indefinite
def fdimFast (a b : T) : T :=
  if supp a && supp b then X87.Ext.ofBits (ofCanon (Libm.fdim (fun a b => X87.propagate [a, b]) cmpKeyB (subX87 .nearestEven) (val a) (val b)).1) else X87.Ext.ofBits indefinite
def remquoFast (a b : T) : T × Int :=
  if supp a && supp b then
    (X87.Ext.ofBits (ofCanon (Libm.remGen .afterRounding (fun a b => X87.propagate [a, b]) (NaN.default X87.fmt) true (val a) (val b)).1),
      Libm.remquoQuot 3 (val a) (val b))
  else (X87.Ext.ofBits indefinite, 0)
def frexpFast (a : T) : T × Int :=
  if supp a then
    let r := Libm.frexp .afterRounding (fun a => X87.propagate [a]) (val a)
    (X87.Ext.ofBits (ofCanon r.1.1), r.2)
  else (X87.Ext.ofBits indefinite, 0)
def ilogbFast (a : T) : Int32 :=
  if supp a then Int32.ofInt (Libm.ilogb ilogbConsts (val a)).1 else Int32.ofInt ilogbConsts.ilogbNaN

@[csimp] theorem fmod_eq_fast : @fmod = @fmodFast := by
  funext a b; unfold fmod fmodFast IEEEFloat.C.fmod
  rw [← Libm.remGen_eq x87Policy X87.fmt rfl rfl]; rfl
@[csimp] theorem remainder_eq_fast : @remainder = @remainderFast := by
  funext a b; unfold remainder remainderFast IEEEFloat.C.remainder
  rw [← Libm.remGen_eq x87Policy X87.fmt rfl rfl]; rfl
@[csimp] theorem ldexp_eq_fast : @ldexp = @ldexpFast := by
  funext a n; unfold ldexp ldexpFast
  rw [← Libm.scalbn_eq x87Policy X87.fmt Format.x87_wf rfl rfl]; rfl
@[csimp] theorem scalbn_eq_fast : @scalbn = @scalbnFast := by
  funext a n; unfold scalbn scalbnFast
  rw [← Libm.scalbn_eq x87Policy X87.fmt Format.x87_wf rfl rfl]; rfl
@[csimp] theorem scalbln_eq_fast : @scalbln = @scalblnFast := by
  funext a n; unfold scalbln scalblnFast
  rw [← Libm.scalbn_eq x87Policy X87.fmt Format.x87_wf rfl rfl]; rfl
@[csimp] theorem logb_eq_fast : @logb = @logbFast := by
  funext a; unfold logb logbFast
  rw [← Libm.logb_eq x87Policy X87.fmt rfl rfl]; rfl
@[csimp] theorem nextafter_eq_fast : @nextafter = @nextafterFast := by
  funext a b; unfold nextafter nextafterFast
  rw [← Libm.nextafter_eq x87Policy cmpKeyB hcmp]; rfl
@[csimp] theorem fdim_eq_fast : @fdim = @fdimFast := by
  funext a b; unfold fdim fdimFast
  rw [← Libm.fdim_eq x87Policy cmpKeyB hcmp _ _ (subX87_eq .nearestEven)]; rfl
@[csimp] theorem remquo_eq_fast : @remquo = @remquoFast := by
  funext a b; unfold remquo remquoFast IEEEFloat.C.remainder
  rw [← Libm.remGen_eq x87Policy X87.fmt rfl rfl, ← Libm.remquoQuot_eq]; rfl
@[csimp] theorem frexp_eq_fast : @frexp = @frexpFast := by
  funext a; unfold frexp frexpFast
  rw [← Libm.frexp_eq x87Policy X87.fmt rfl rfl]; rfl
@[csimp] theorem ilogb_eq_fast : @ilogb = @ilogbFast := by
  funext a; unfold ilogb ilogbFast
  rw [← Libm.ilogb_eq]

/-- `nexttowardl(x, y)` (7.12.11.4): `nextafterl`, both operands being
`long double` (after the hook of `nextafter`, so that it compiles to the
integer form). -/
def nexttoward (a b : T) : T := nextafter a b

/-! ### The results are permitted, on supported operands

On supported encodings the result is `ofCanon r` for a permitted `r`
(on the operand values `val`). -/

private theorem hf : X87.fmt.WF := Format.x87_wf

theorem fmod_permitted (a b : T) (h : (supp a && supp b) = true) :
    (fmod a b).toBits = ofCanon (IEEEFloat.C.fmod x87Policy (val a) (val b)).1 ∧
      IEEEFloat.C.FmodPermitted (val a) (val b) (IEEEFloat.C.fmod x87Policy (val a) (val b)).1 := by
  rw [fmod, ite_eq_left h]
  exact ⟨X87.Ext.toBits_ofBits _, IEEEFloat.C.fmod_permitted x87Policy x87Policy_nan_lawful x87Policy_nan_quiet (fun _ => rfl) hf _ _⟩
theorem remainder_permitted (a b : T) (h : (supp a && supp b) = true) :
    (remainder a b).toBits = ofCanon (IEEEFloat.C.remainder x87Policy (val a) (val b)).1 ∧
      IEEEFloat.C.RemainderPermitted (val a) (val b) (IEEEFloat.C.remainder x87Policy (val a) (val b)).1 := by
  rw [remainder, ite_eq_left h]
  exact ⟨X87.Ext.toBits_ofBits _, IEEEFloat.C.remainder_permitted x87Policy x87Policy_nan_lawful x87Policy_nan_quiet (fun _ => rfl) hf _ _⟩
theorem ldexp_permitted (a : T) (n : Int32) (h : (supp a) = true) :
    (ldexp a n).toBits = ofCanon (IEEEFloat.C.scalbn x87Policy .nearestEven (val a) n.toInt).1 ∧
      IEEEFloat.C.ScalbnPermitted (val a) n.toInt (IEEEFloat.C.scalbn x87Policy .nearestEven (val a) n.toInt).1 := by
  rw [ldexp, ite_eq_left h]
  exact ⟨X87.Ext.toBits_ofBits _, IEEEFloat.C.scalbn_permitted x87Policy x87Policy_nan_lawful x87Policy_nan_quiet (fun _ => rfl) hf _ _⟩
theorem scalbn_permitted (a : T) (n : Int32) (h : (supp a) = true) :
    (scalbn a n).toBits = ofCanon (IEEEFloat.C.scalbn x87Policy .nearestEven (val a) n.toInt).1 ∧
      IEEEFloat.C.ScalbnPermitted (val a) n.toInt (IEEEFloat.C.scalbn x87Policy .nearestEven (val a) n.toInt).1 := by
  rw [scalbn, ite_eq_left h]
  exact ⟨X87.Ext.toBits_ofBits _, IEEEFloat.C.scalbn_permitted x87Policy x87Policy_nan_lawful x87Policy_nan_quiet (fun _ => rfl) hf _ _⟩
theorem scalbln_permitted (a : T) (n : Int64) (h : (supp a) = true) :
    (scalbln a n).toBits = ofCanon (IEEEFloat.C.scalbn x87Policy .nearestEven (val a) n.toInt).1 ∧
      IEEEFloat.C.ScalbnPermitted (val a) n.toInt (IEEEFloat.C.scalbn x87Policy .nearestEven (val a) n.toInt).1 := by
  rw [scalbln, ite_eq_left h]
  exact ⟨X87.Ext.toBits_ofBits _, IEEEFloat.C.scalbn_permitted x87Policy x87Policy_nan_lawful x87Policy_nan_quiet (fun _ => rfl) hf _ _⟩
theorem logb_permitted (a : T) (h : (supp a) = true) :
    (logb a).toBits = ofCanon (IEEEFloat.C.logb x87Policy (val a)).1 ∧
      IEEEFloat.C.LogbPermitted (val a) (IEEEFloat.C.logb x87Policy (val a)).1 := by
  rw [logb, ite_eq_left h]
  exact ⟨X87.Ext.toBits_ofBits _, IEEEFloat.C.logb_permitted x87Policy x87Policy_nan_lawful x87Policy_nan_quiet (fun _ => rfl) hf _⟩
theorem nextafter_permitted (a b : T) (h : (supp a && supp b) = true) :
    (nextafter a b).toBits = ofCanon (IEEEFloat.C.nextafter x87Policy (val a) (val b)).1 ∧
      IEEEFloat.C.NextafterPermitted (val a) (val b) (IEEEFloat.C.nextafter x87Policy (val a) (val b)).1 := by
  rw [nextafter, ite_eq_left h]
  exact ⟨X87.Ext.toBits_ofBits _, IEEEFloat.C.nextafter_permitted x87Policy x87Policy_nan_lawful x87Policy_nan_quiet hf _ _⟩
theorem fdim_permitted (a b : T) (h : (supp a && supp b) = true) :
    (fdim a b).toBits =
        ofCanon (IEEEFloat.C.fdim x87Policy (Spec.sub x87Policy X87.fmt .nearestEven) (val a) (val b)).1 ∧
      IEEEFloat.C.FdimPermitted (val a) (val b)
        (IEEEFloat.C.fdim x87Policy (Spec.sub x87Policy X87.fmt .nearestEven) (val a) (val b)).1 := by
  rw [fdim, ite_eq_left h]
  exact ⟨X87.Ext.toBits_ofBits _, IEEEFloat.C.fdim_permitted x87Policy x87Policy_nan_lawful x87Policy_nan_quiet hf _
    (fun x y hx hy hc => IEEEFloat.C.sub_gt x87Policy x87Policy_sameRounding x87Policy_nan_lawful hf
      x y hx hy hc) _ _⟩
theorem nexttoward_permitted (a b : T) (h : (supp a && supp b) = true) :
    (nexttoward a b).toBits = ofCanon (IEEEFloat.C.nextafter x87Policy (val a) (val b)).1 ∧
      IEEEFloat.C.NextafterPermitted (val a) (val b)
        (IEEEFloat.C.nextafter x87Policy (val a) (val b)).1 :=
  nextafter_permitted a b h
theorem remquo_permitted (a b : T) (h : (supp a && supp b) = true) :
    (remquo a b).1.toBits = ofCanon (IEEEFloat.C.remainder x87Policy (val a) (val b)).1 ∧
      IEEEFloat.C.RemquoPermitted (val a) (val b) (IEEEFloat.C.remainder x87Policy (val a) (val b)).1
        (remquo a b).2 := by
  rw [remquo, ite_eq_left h]
  exact ⟨X87.Ext.toBits_ofBits _, IEEEFloat.C.remquo_permitted x87Policy x87Policy_nan_lawful x87Policy_nan_quiet (fun _ => rfl) hf _ _⟩
theorem frexp_permitted (a : T) (h : supp a = true) :
    (frexp a).1.toBits = ofCanon (IEEEFloat.C.frexp x87Policy (val a)).1.1 ∧
      IEEEFloat.C.FrexpPermitted (val a) (IEEEFloat.C.frexp x87Policy (val a)).1.1 (frexp a).2 := by
  have key : ∀ p : (Bits X87.fmt × Flags) × Int, IEEEFloat.C.FrexpPermitted (val a) p.1.1 p.2 →
      (X87.Ext.ofBits (ofCanon p.1.1), p.2).1.toBits = ofCanon p.1.1 ∧
        IEEEFloat.C.FrexpPermitted (val a) p.1.1 (X87.Ext.ofBits (ofCanon p.1.1), p.2).2 :=
    fun _ hp => ⟨X87.Ext.toBits_ofBits _, hp⟩
  rw [frexp, ite_eq_left h]
  exact key (IEEEFloat.C.frexp x87Policy (val a)) (IEEEFloat.C.frexp_permitted x87Policy
    x87Policy_nan_lawful x87Policy_nan_quiet (fun _ => rfl) hf (val a))
theorem ilogb_permitted (a : T) (h : supp a = true) :
    IEEEFloat.C.IlogbPermitted (val a) (ilogb a).toInt := by
  rw [ilogb, ite_eq_left h]
  exact IEEEFloat.C.ilogb_int32_permitted ilogbConsts (Or.inl rfl) (Or.inr rfl) hf (by decide) _

end LongDouble

end C
end X86Float
