/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.Basic
public import AArch64Float.C.LongDouble
public import AArch64Float.Theory.QuietNaN
public import AArch64Float.Theory.Policy
public import AArch64Float.F128.Theory
public import IEEEFloat.C.LibmPermitted

open IEEEFloat

@[expose] public section

/-!
# The exactly specified C library functions on AArch64

`fmod`, `remainder`, `remquo`, `frexp`, `ldexp`, `scalbn`, `scalbln`,
`ilogb`, `logb`, `nextafter`, `nexttoward` and `fdim` (C11 7.12.6, 7.12.10
to 7.12.12, Annex F.10) for `double` and `float` (`C.Double`, `C.Single`,
the A64 NaN rules in the default environment, `aarch64Policy Env.default`)
and the binary128 `long double` (`C.LongDouble`, the soft-float policy
`f128Policy`): the format-generic specifications of
`IEEEFloat/C/LibmSpec.lean`.  The specifications are `AArch64Float.Libm.F64`,
`Libm.F32` and `Libm.F128`, each with a `@[csimp]` hook to its integer
implementation (`AArch64Float.Fast.Libm`, `AArch64Float.F128.Fast`), proved
equal; the C view's functions are defined on them after the hooks.

The choices C leaves open are those of the x86 view (`X86Float/C/Libm.lean`),
at this target's NaN rules: a NaN operand gives the first signalling NaN,
else the first quiet NaN, quieted (FPProcessNaNs), and an invalid operation
gives the default NaN (`defaultNaN`; for `long double` the soft-float
`0x7FFF_FFFF…`); `remquo` stores three quotient bits; `frexp` stores `0`
for an infinity or a NaN; `fdim` subtracts with `fsub` (or `__subtf3`).
`FP_ILOGB0` and `FP_ILOGBNAN` are the parameters `ilogbConsts`, `INT_MIN`
and `INT_MAX` here; the hardware run (`tests/libm/exact_oracle.c`) reports
the host's values.
-/

namespace AArch64Float

namespace C

/-- `FP_ILOGB0` and `FP_ILOGBNAN` (C11 7.12 ¶8) of the AArch64 view:
`INT_MIN` and `INT_MAX`, to be confirmed by the hardware run. -/
def ilogbConsts : IEEEFloat.ILogbConsts := ⟨-2 ^ 31, 2 ^ 31 - 1⟩

/-- The default environment does not flush. -/
theorem flushOutput_default (g : Format) : (aarch64Policy Env.default).flushOutput g = none := by
  show AArch64Float.flushOutput Env.default g = none
  unfold AArch64Float.flushOutput; split <;> rfl

/-- In the default environment the A64 policy rounds as the reference does. -/
theorem default_sameRounding : (aarch64Policy Env.default).SameRounding IEEEFloat.C.refPolicy :=
  ⟨fun g h => absurd (flushOutput_default g) h,
    by funext g; show AArch64Float.flushInput Env.default g = none
       unfold AArch64Float.flushInput; split <;> rfl,
    funext flushOutput_default, rfl⟩

/-- The binary128 policy rounds as the reference. -/
theorem f128_sameRounding : F128.f128Policy.SameRounding IEEEFloat.C.refPolicy :=
  ⟨fun _ h => absurd rfl h, rfl, rfl, rfl⟩

/-- A64 NaN selection gives quiet NaNs. -/
theorem nanRules_quiet (N : NaNRules) (h1 : ∀ {f : Format} (a : Bits f), N.nan1 a = selectNaN false [a])
    (h2 : ∀ {f : Format} (a b : Bits f), N.nan2 a b = selectNaN false [a, b])
    (hd : ∀ {f : Format}, f.WF → (N.defaultNaN f).isQNaN = true) : N.Quiet where
  nan1_some {f} hf a ha := by
    obtain ⟨r, hr⟩ := selectNaN_isSome (dn := false) (ops := [a]) (by simp) ha
    exact ⟨r, (h1 a).trans hr, selectNaN_isQNaN hf hr⟩
  nan2_some {f} hf a b h := by
    have : ∃ c, c ∈ [a, b] ∧ c.isNaN = true := by
      cases ha : a.isNaN
      · exact ⟨b, by simp, by simpa [ha] using h⟩
      · exact ⟨a, by simp, ha⟩
    obtain ⟨c, hc, hn⟩ := this
    obtain ⟨r, hr⟩ := selectNaN_isSome (dn := false) hc hn
    exact ⟨r, (h2 a b).trans hr, selectNaN_isQNaN hf hr⟩
  defaultNaN_isQNaN hf := hd hf

theorem default_nan_quiet : (aarch64Policy Env.default).nan.Quiet :=
  nanRules_quiet _ (fun _ => rfl) (fun _ _ => rfl) defaultNaN_isQNaN

theorem f128_nan_quiet : F128.f128Policy.nan.Quiet :=
  nanRules_quiet _ (fun _ => rfl) (fun _ _ => rfl) F128.softDefaultNaN_isQNaN

end C

open IEEEFloat.Fast

namespace Libm
namespace F64

/-- `fmod(x, y)` with its flags (C11 7.12.10.1, F.10.7.1). -/
def fmodWith (a b : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.fmod (f := Format.binary64) (aarch64Policy Env.default) a.toBits b.toBits)
/-- `remainder(x, y)` with its flags (7.12.10.2, F.10.7.2). -/
def remainderWith (a b : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.remainder (f := Format.binary64) (aarch64Policy Env.default) a.toBits b.toBits)
/-- `remquo(x, y, &q)` with its flags (7.12.10.3, F.10.7.3). -/
def remquoWith (a b : IEEEFloat.F64) : (IEEEFloat.F64 × Flags) × Int :=
  let r := IEEEFloat.C.remquo (f := Format.binary64) (aarch64Policy Env.default) 3 a.toBits b.toBits
  (IEEEFloat.F64.lift r.1, r.2)
/-- `frexp(x, &e)` with its flags (7.12.6.4, F.10.3.4). -/
def frexpWith (a : IEEEFloat.F64) : (IEEEFloat.F64 × Flags) × Int :=
  let r := IEEEFloat.C.frexp (f := Format.binary64) (aarch64Policy Env.default) a.toBits
  (IEEEFloat.F64.lift r.1, r.2)
/-- `scalbn(x, n)`, `scalbln` and `ldexp` in mode `rm` with their flags
(7.12.6.13, 7.12.6.6, F.10.3.13). -/
def scalbnWith (rm : RoundingMode) (a : IEEEFloat.F64) (n : Int) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.scalbn (f := Format.binary64) (aarch64Policy Env.default) rm a.toBits n)
/-- `ilogb(x)` with its flags (7.12.6.5, F.10.3.5). -/
def ilogbWith (a : IEEEFloat.F64) : Int32 × Flags :=
  let r := IEEEFloat.C.ilogb (f := Format.binary64) C.ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
/-- `logb(x)` with its flags (7.12.6.11, F.10.3.11). -/
def logbWith (a : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.logb (f := Format.binary64) (aarch64Policy Env.default) a.toBits)
/-- `nextafter(x, y)` with its flags (7.12.11.3, F.10.8.3). -/
def nextafterWith (a b : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.nextafter (f := Format.binary64) (aarch64Policy Env.default) a.toBits b.toBits)
/-- `nexttoward(x, y)` with its flags (7.12.11.4, F.10.8.4), `y` a binary128
`long double`. -/
def nexttowardWith (a : IEEEFloat.F64) (b : IEEEFloat.F128) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.nexttoward (f := Format.binary64) (g := Format.binary128) (aarch64Policy Env.default) (convertNaN false Format.binary128 Format.binary64) a.toBits b.toBits)
/-- `fdim(x, y)` in mode `rm` with its flags (7.12.12.1, F.10.9.1). -/
def fdimWith (rm : RoundingMode) (a b : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.C.fdim (f := Format.binary64) (aarch64Policy Env.default) (Spec.sub (aarch64Policy Env.default) Format.binary64 rm) a.toBits b.toBits)

end F64
end Libm

namespace Fast.Libm.F64

/-- The integer `fmod` (`IEEEFloat.Fast.Libm.remGen`). -/
def fmodWith (a b : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.remGen (f := Format.binary64) .beforeRounding (fun a b => selectNaN false [a, b]) (defaultNaN Format.binary64) false a.toBits b.toBits)
/-- The integer `remainder`. -/
def remainderWith (a b : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.remGen (f := Format.binary64) .beforeRounding (fun a b => selectNaN false [a, b]) (defaultNaN Format.binary64) true a.toBits b.toBits)
/-- The integer `remquo`. -/
def remquoWith (a b : IEEEFloat.F64) : (IEEEFloat.F64 × Flags) × Int :=
  (IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.remGen (f := Format.binary64) .beforeRounding (fun a b => selectNaN false [a, b]) (defaultNaN Format.binary64) true a.toBits b.toBits),
   IEEEFloat.Fast.Libm.remquoQuot (f := Format.binary64) 3 a.toBits b.toBits)
/-- The integer `frexp`. -/
def frexpWith (a : IEEEFloat.F64) : (IEEEFloat.F64 × Flags) × Int :=
  let r := IEEEFloat.Fast.Libm.frexp (f := Format.binary64) .beforeRounding (fun a => selectNaN false [a]) a.toBits
  (IEEEFloat.F64.lift r.1, r.2)
/-- The integer `scalbn`. -/
def scalbnWith (rm : RoundingMode) (a : IEEEFloat.F64) (n : Int) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.scalbn (f := Format.binary64) .beforeRounding (fun a => selectNaN false [a]) rm a.toBits n)
/-- The integer `ilogb`. -/
def ilogbWith (a : IEEEFloat.F64) : Int32 × Flags :=
  let r := IEEEFloat.Fast.Libm.ilogb (f := Format.binary64) C.ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
/-- The integer `logb`. -/
def logbWith (a : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.logb (f := Format.binary64) .beforeRounding (fun a => selectNaN false [a]) a.toBits)
/-- The integer `nextafter`. -/
def nextafterWith (a b : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.nextafter (f := Format.binary64) (fun a b => selectNaN false [a, b]) cmpKeyB a.toBits b.toBits)
/-- The integer `nexttoward`. -/
def nexttowardWith (a : IEEEFloat.F64) (b : IEEEFloat.F128) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.nexttoward (f := Format.binary64) (fun a => selectNaN false [a]) (fun a b => selectNaN false [a, b]) (convertNaN false Format.binary128 Format.binary64) a.toBits b.toBits)
/-- The integer `fdim`. -/
def fdimWith (rm : RoundingMode) (a b : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.fdim (f := Format.binary64) (fun a b => selectNaN false [a, b]) cmpKeyB (fun x y => let r := AArch64Float.F64.subWith rm (IEEEFloat.F64.ofBits x) (IEEEFloat.F64.ofBits y); (r.1.toBits, r.2)) a.toBits b.toBits)

end Fast.Libm.F64

namespace Libm
namespace F64

private theorem hcmp : ∀ a b : Bits Format.binary64, cmpKeyB a b = Spec.cmp Format.binary64 a b :=
  fun a b => (cmpKeyB_eq (by decide) a b).trans (IEEEFloat.Ref.cmp_eq_spec _ a b)

private theorem remGen_eq' (near : Bool) (a b : Bits Format.binary64) :
    IEEEFloat.Fast.Libm.remGen (f := Format.binary64) .beforeRounding (fun a b => selectNaN false [a, b]) (defaultNaN Format.binary64) near a b = IEEEFloat.C.remGen (aarch64Policy Env.default) near a b := by
  skip
  exact IEEEFloat.Fast.Libm.remGen_eq (aarch64Policy Env.default) Format.binary64 (C.flushOutput_default Format.binary64) rfl near a b

@[csimp] theorem fmodWith_eq_fast : @fmodWith = @Fast.Libm.F64.fmodWith := by
  funext a b; exact congrArg IEEEFloat.F64.lift (remGen_eq' false a.toBits b.toBits).symm
@[csimp] theorem remainderWith_eq_fast : @remainderWith = @Fast.Libm.F64.remainderWith := by
  funext a b; exact congrArg IEEEFloat.F64.lift (remGen_eq' true a.toBits b.toBits).symm
@[csimp] theorem remquoWith_eq_fast : @remquoWith = @Fast.Libm.F64.remquoWith := by
  funext a b
  exact Prod.ext (congrArg IEEEFloat.F64.lift (remGen_eq' true a.toBits b.toBits).symm)
    (IEEEFloat.Fast.Libm.remquoQuot_eq (f := Format.binary64) 3 a.toBits b.toBits).symm
@[csimp] theorem frexpWith_eq_fast : @frexpWith = @Fast.Libm.F64.frexpWith := by
  funext a
  exact (congrArg (fun r => (IEEEFloat.F64.lift r.1, r.2)) (IEEEFloat.Fast.Libm.frexp_eq (aarch64Policy Env.default) Format.binary64 (C.flushOutput_default Format.binary64) rfl a.toBits)).symm
@[csimp] theorem scalbnWith_eq_fast : @scalbnWith = @Fast.Libm.F64.scalbnWith := by
  funext rm a n
  exact congrArg IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.scalbn_eq (aarch64Policy Env.default) Format.binary64 (by decide) (C.flushOutput_default Format.binary64) rfl rm a.toBits n).symm
@[csimp] theorem ilogbWith_eq_fast : @ilogbWith = @Fast.Libm.F64.ilogbWith := by
  funext a
  exact (congrArg (fun r => (Int32.ofInt r.1, r.2)) (IEEEFloat.Fast.Libm.ilogb_eq (f := Format.binary64) C.ilogbConsts a.toBits)).symm
@[csimp] theorem logbWith_eq_fast : @logbWith = @Fast.Libm.F64.logbWith := by
  funext a; exact congrArg IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.logb_eq (aarch64Policy Env.default) Format.binary64 (C.flushOutput_default Format.binary64) rfl a.toBits).symm
@[csimp] theorem nextafterWith_eq_fast : @nextafterWith = @Fast.Libm.F64.nextafterWith := by
  funext a b; exact congrArg IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.nextafter_eq (f := Format.binary64) (aarch64Policy Env.default) cmpKeyB hcmp a.toBits b.toBits).symm
@[csimp] theorem nexttowardWith_eq_fast : @nexttowardWith = @Fast.Libm.F64.nexttowardWith := by
  funext a b; exact congrArg IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.nexttoward_eq (f := Format.binary64) (g := Format.binary128) (aarch64Policy Env.default) _ a.toBits b.toBits).symm
@[csimp] theorem fdimWith_eq_fast : @fdimWith = @Fast.Libm.F64.fdimWith := by
  funext rm a b
  exact congrArg IEEEFloat.F64.lift (IEEEFloat.Fast.Libm.fdim_eq (f := Format.binary64) (aarch64Policy Env.default) cmpKeyB hcmp _ _ (fun _ _ => rfl) a.toBits b.toBits).symm

end F64
end Libm

namespace C
namespace Double

/-- `fmod(x, y)` with its flags (7.12.10.1). -/
def fmodWith (a b : T) : T × Flags := Libm.F64.fmodWith a b
/-- `remainder(x, y)` with its flags (7.12.10.2). -/
def remainderWith (a b : T) : T × Flags := Libm.F64.remainderWith a b
/-- `remquo(x, y, &q)` with its flags (7.12.10.3). -/
def remquoWith (a b : T) : (T × Flags) × Int := Libm.F64.remquoWith a b
/-- `frexp(x, &e)` with its flags (7.12.6.4). -/
def frexpWith (a : T) : (T × Flags) × Int := Libm.F64.frexpWith a
/-- `ldexp(x, n)` in mode `rm` with its flags (7.12.6.6). -/
def ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := Libm.F64.scalbnWith rm a n.toInt
/-- `scalbn(x, n)` in mode `rm` with its flags (7.12.6.13). -/
def scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := Libm.F64.scalbnWith rm a n.toInt
/-- `scalbln(x, n)` in mode `rm` with its flags (7.12.6.13). -/
def scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags := Libm.F64.scalbnWith rm a n.toInt
/-- `ilogb(x)` with its flags (7.12.6.5). -/
def ilogbWith (a : T) : Int32 × Flags := Libm.F64.ilogbWith a
/-- `logb(x)` with its flags (7.12.6.11). -/
def logbWith (a : T) : T × Flags := Libm.F64.logbWith a
/-- `nextafter(x, y)` with its flags (7.12.11.3). -/
def nextafterWith (a b : T) : T × Flags := Libm.F64.nextafterWith a b
/-- `nexttoward(x, y)` with its flags (7.12.11.4), `y` a `long double`. -/
def nexttowardWith (a : T) (b : IEEEFloat.F128) : T × Flags := Libm.F64.nexttowardWith a b
/-- `fdim(x, y)` in mode `rm` with its flags (7.12.12.1). -/
def fdimWith (rm : RoundingMode) (a b : T) : T × Flags := Libm.F64.fdimWith rm a b

/-- `fmod(x, y)`. -/
def fmod (a b : T) : T := (fmodWith a b).1
/-- `remainder(x, y)`. -/
def remainder (a b : T) : T := (remainderWith a b).1
/-- `remquo(x, y, &q)`: the remainder and `q`. -/
def remquo (a b : T) : T × Int := let r := remquoWith a b; (r.1.1, r.2)
/-- `frexp(x, &e)`: the fraction and `e`. -/
def frexp (a : T) : T × Int := let r := frexpWith a; (r.1.1, r.2)
/-- `ldexp(x, n)`. -/
def ldexp (a : T) (n : Int32) : T := (ldexpWith .nearestEven a n).1
/-- `scalbn(x, n)`. -/
def scalbn (a : T) (n : Int32) : T := (scalbnWith .nearestEven a n).1
/-- `scalbln(x, n)`. -/
def scalbln (a : T) (n : Int64) : T := (scalblnWith .nearestEven a n).1
/-- `ilogb(x)`. -/
def ilogb (a : T) : Int32 := (ilogbWith a).1
/-- `logb(x)`. -/
def logb (a : T) : T := (logbWith a).1
/-- `nextafter(x, y)`. -/
def nextafter (a b : T) : T := (nextafterWith a b).1
/-- `nexttoward(x, y)`. -/
def nexttoward (a : T) (b : IEEEFloat.F128) : T := (nexttowardWith a b).1
/-- `fdim(x, y)`. -/
def fdim (a b : T) : T := (fdimWith .nearestEven a b).1

/-! ### The results are permitted -/

private theorem hf : Format.binary64.WF := by decide
private theorem bits (r : Bits Format.binary64) : (IEEEFloat.F64.ofBits r).toBits = r := IEEEFloat.F64.toBits_ofBits r

theorem fmod_permitted (a b : T) :
    IEEEFloat.C.FmodPermitted (f := Format.binary64) a.toBits b.toBits (fmod a b).toBits := by
  have e : fmod a b = IEEEFloat.F64.ofBits (IEEEFloat.C.fmod (f := Format.binary64) (aarch64Policy Env.default) a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.fmod_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem remainder_permitted (a b : T) :
    IEEEFloat.C.RemainderPermitted (f := Format.binary64) a.toBits b.toBits (remainder a b).toBits := by
  have e : remainder a b =
      IEEEFloat.F64.ofBits (IEEEFloat.C.remainder (f := Format.binary64) (aarch64Policy Env.default) a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.remainder_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem remquo_permitted (a b : T) :
    IEEEFloat.C.RemquoPermitted (f := Format.binary64) a.toBits b.toBits (remquo a b).1.toBits (remquo a b).2 := by
  have e : remquo a b = (IEEEFloat.F64.ofBits (IEEEFloat.C.remainder (f := Format.binary64) (aarch64Policy Env.default) a.toBits b.toBits).1,
      IEEEFloat.C.remquoQuot (f := Format.binary64) 3 a.toBits b.toBits) := rfl
  rw [e, bits]; exact IEEEFloat.C.remquo_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem frexp_permitted (a : T) :
    IEEEFloat.C.FrexpPermitted (f := Format.binary64) a.toBits (frexp a).1.toBits (frexp a).2 := by
  have e : frexp a = (IEEEFloat.F64.ofBits (IEEEFloat.C.frexp (f := Format.binary64) (aarch64Policy Env.default) a.toBits).1.1,
      (IEEEFloat.C.frexp (f := Format.binary64) (aarch64Policy Env.default) a.toBits).2) := rfl
  rw [e, bits]; exact IEEEFloat.C.frexp_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _
theorem ldexp_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary64) a.toBits n.toInt (ldexp a n).toBits := by
  have e : ldexp a n =
      IEEEFloat.F64.ofBits (IEEEFloat.C.scalbn (f := Format.binary64) (aarch64Policy Env.default) .nearestEven a.toBits n.toInt).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.scalbn_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem scalbn_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary64) a.toBits n.toInt (scalbn a n).toBits := by
  have e : scalbn a n =
      IEEEFloat.F64.ofBits (IEEEFloat.C.scalbn (f := Format.binary64) (aarch64Policy Env.default) .nearestEven a.toBits n.toInt).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.scalbn_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem scalbln_permitted (a : T) (n : Int64) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary64) a.toBits n.toInt (scalbln a n).toBits := by
  have e : scalbln a n =
      IEEEFloat.F64.ofBits (IEEEFloat.C.scalbn (f := Format.binary64) (aarch64Policy Env.default) .nearestEven a.toBits n.toInt).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.scalbn_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem logb_permitted (a : T) : IEEEFloat.C.LogbPermitted (f := Format.binary64) a.toBits (logb a).toBits := by
  have e : logb a = IEEEFloat.F64.ofBits (IEEEFloat.C.logb (f := Format.binary64) (aarch64Policy Env.default) a.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.logb_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _
theorem nextafter_permitted (a b : T) :
    IEEEFloat.C.NextafterPermitted (f := Format.binary64) a.toBits b.toBits (nextafter a b).toBits := by
  have e : nextafter a b =
      IEEEFloat.F64.ofBits (IEEEFloat.C.nextafter (f := Format.binary64) (aarch64Policy Env.default) a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.nextafter_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet hf _ _
theorem nexttoward_permitted (a : T) (b : IEEEFloat.F128) :
    IEEEFloat.C.NexttowardPermitted (f := Format.binary64) (g := Format.binary128) a.toBits b.toBits (nexttoward a b).toBits := by
  have e : nexttoward a b = IEEEFloat.F64.ofBits
      (IEEEFloat.C.nexttoward (f := Format.binary64) (g := Format.binary128) (aarch64Policy Env.default) (convertNaN false Format.binary128 Format.binary64) a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.nexttoward_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet hf _ (fun y _ => IEEEFloat.C.isNaN_of_isQNaN (convertNaN_isQNaN hf false y)) _ _
theorem fdim_permitted (a b : T) :
    IEEEFloat.C.FdimPermitted (f := Format.binary64) a.toBits b.toBits (fdim a b).toBits := by
  have e : fdim a b = IEEEFloat.F64.ofBits
      (IEEEFloat.C.fdim (f := Format.binary64) (aarch64Policy Env.default) (Spec.sub (aarch64Policy Env.default) Format.binary64 .nearestEven) a.toBits b.toBits).1 := rfl
  rw [e, bits]
  exact IEEEFloat.C.fdim_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet hf _
    (fun x y hx hy hc => IEEEFloat.C.sub_gt (aarch64Policy Env.default) C.default_sameRounding (aarch64Policy_nan_lawful Env.default) hf x y hx hy hc) _ _
theorem ilogb_permitted (a : T) :
    IEEEFloat.C.IlogbPermitted (f := Format.binary64) a.toBits (ilogb a).toInt :=
  IEEEFloat.C.ilogb_int32_permitted C.ilogbConsts (Or.inl rfl) (Or.inl rfl) hf (by decide) _

end Double
end C

namespace Libm
namespace F32

/-- `fmod(x, y)` with its flags (C11 7.12.10.1, F.10.7.1). -/
def fmodWith (a b : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.fmod (f := Format.binary32) (aarch64Policy Env.default) a.toBits b.toBits)
/-- `remainder(x, y)` with its flags (7.12.10.2, F.10.7.2). -/
def remainderWith (a b : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.remainder (f := Format.binary32) (aarch64Policy Env.default) a.toBits b.toBits)
/-- `remquo(x, y, &q)` with its flags (7.12.10.3, F.10.7.3). -/
def remquoWith (a b : IEEEFloat.F32) : (IEEEFloat.F32 × Flags) × Int :=
  let r := IEEEFloat.C.remquo (f := Format.binary32) (aarch64Policy Env.default) 3 a.toBits b.toBits
  (IEEEFloat.F32.lift r.1, r.2)
/-- `frexp(x, &e)` with its flags (7.12.6.4, F.10.3.4). -/
def frexpWith (a : IEEEFloat.F32) : (IEEEFloat.F32 × Flags) × Int :=
  let r := IEEEFloat.C.frexp (f := Format.binary32) (aarch64Policy Env.default) a.toBits
  (IEEEFloat.F32.lift r.1, r.2)
/-- `scalbn(x, n)`, `scalbln` and `ldexp` in mode `rm` with their flags
(7.12.6.13, 7.12.6.6, F.10.3.13). -/
def scalbnWith (rm : RoundingMode) (a : IEEEFloat.F32) (n : Int) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.scalbn (f := Format.binary32) (aarch64Policy Env.default) rm a.toBits n)
/-- `ilogb(x)` with its flags (7.12.6.5, F.10.3.5). -/
def ilogbWith (a : IEEEFloat.F32) : Int32 × Flags :=
  let r := IEEEFloat.C.ilogb (f := Format.binary32) C.ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
/-- `logb(x)` with its flags (7.12.6.11, F.10.3.11). -/
def logbWith (a : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.logb (f := Format.binary32) (aarch64Policy Env.default) a.toBits)
/-- `nextafter(x, y)` with its flags (7.12.11.3, F.10.8.3). -/
def nextafterWith (a b : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.nextafter (f := Format.binary32) (aarch64Policy Env.default) a.toBits b.toBits)
/-- `nexttoward(x, y)` with its flags (7.12.11.4, F.10.8.4), `y` a binary128
`long double`. -/
def nexttowardWith (a : IEEEFloat.F32) (b : IEEEFloat.F128) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.nexttoward (f := Format.binary32) (g := Format.binary128) (aarch64Policy Env.default) (convertNaN false Format.binary128 Format.binary32) a.toBits b.toBits)
/-- `fdim(x, y)` in mode `rm` with its flags (7.12.12.1, F.10.9.1). -/
def fdimWith (rm : RoundingMode) (a b : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.C.fdim (f := Format.binary32) (aarch64Policy Env.default) (Spec.sub (aarch64Policy Env.default) Format.binary32 rm) a.toBits b.toBits)

end F32
end Libm

namespace Fast.Libm.F32

/-- The integer `fmod` (`IEEEFloat.Fast.Libm.remGen`). -/
def fmodWith (a b : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.remGen (f := Format.binary32) .beforeRounding (fun a b => selectNaN false [a, b]) (defaultNaN Format.binary32) false a.toBits b.toBits)
/-- The integer `remainder`. -/
def remainderWith (a b : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.remGen (f := Format.binary32) .beforeRounding (fun a b => selectNaN false [a, b]) (defaultNaN Format.binary32) true a.toBits b.toBits)
/-- The integer `remquo`. -/
def remquoWith (a b : IEEEFloat.F32) : (IEEEFloat.F32 × Flags) × Int :=
  (IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.remGen (f := Format.binary32) .beforeRounding (fun a b => selectNaN false [a, b]) (defaultNaN Format.binary32) true a.toBits b.toBits),
   IEEEFloat.Fast.Libm.remquoQuot (f := Format.binary32) 3 a.toBits b.toBits)
/-- The integer `frexp`. -/
def frexpWith (a : IEEEFloat.F32) : (IEEEFloat.F32 × Flags) × Int :=
  let r := IEEEFloat.Fast.Libm.frexp (f := Format.binary32) .beforeRounding (fun a => selectNaN false [a]) a.toBits
  (IEEEFloat.F32.lift r.1, r.2)
/-- The integer `scalbn`. -/
def scalbnWith (rm : RoundingMode) (a : IEEEFloat.F32) (n : Int) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.scalbn (f := Format.binary32) .beforeRounding (fun a => selectNaN false [a]) rm a.toBits n)
/-- The integer `ilogb`. -/
def ilogbWith (a : IEEEFloat.F32) : Int32 × Flags :=
  let r := IEEEFloat.Fast.Libm.ilogb (f := Format.binary32) C.ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
/-- The integer `logb`. -/
def logbWith (a : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.logb (f := Format.binary32) .beforeRounding (fun a => selectNaN false [a]) a.toBits)
/-- The integer `nextafter`. -/
def nextafterWith (a b : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.nextafter (f := Format.binary32) (fun a b => selectNaN false [a, b]) cmpKeyB a.toBits b.toBits)
/-- The integer `nexttoward`. -/
def nexttowardWith (a : IEEEFloat.F32) (b : IEEEFloat.F128) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.nexttoward (f := Format.binary32) (fun a => selectNaN false [a]) (fun a b => selectNaN false [a, b]) (convertNaN false Format.binary128 Format.binary32) a.toBits b.toBits)
/-- The integer `fdim`. -/
def fdimWith (rm : RoundingMode) (a b : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.fdim (f := Format.binary32) (fun a b => selectNaN false [a, b]) cmpKeyB (fun x y => let r := AArch64Float.F32.subWith rm (IEEEFloat.F32.ofBits x) (IEEEFloat.F32.ofBits y); (r.1.toBits, r.2)) a.toBits b.toBits)

end Fast.Libm.F32

namespace Libm
namespace F32

private theorem hcmp : ∀ a b : Bits Format.binary32, cmpKeyB a b = Spec.cmp Format.binary32 a b :=
  fun a b => (cmpKeyB_eq (by decide) a b).trans (IEEEFloat.Ref.cmp_eq_spec _ a b)

private theorem remGen_eq' (near : Bool) (a b : Bits Format.binary32) :
    IEEEFloat.Fast.Libm.remGen (f := Format.binary32) .beforeRounding (fun a b => selectNaN false [a, b]) (defaultNaN Format.binary32) near a b = IEEEFloat.C.remGen (aarch64Policy Env.default) near a b := by
  skip
  exact IEEEFloat.Fast.Libm.remGen_eq (aarch64Policy Env.default) Format.binary32 (C.flushOutput_default Format.binary32) rfl near a b

@[csimp] theorem fmodWith_eq_fast : @fmodWith = @Fast.Libm.F32.fmodWith := by
  funext a b; exact congrArg IEEEFloat.F32.lift (remGen_eq' false a.toBits b.toBits).symm
@[csimp] theorem remainderWith_eq_fast : @remainderWith = @Fast.Libm.F32.remainderWith := by
  funext a b; exact congrArg IEEEFloat.F32.lift (remGen_eq' true a.toBits b.toBits).symm
@[csimp] theorem remquoWith_eq_fast : @remquoWith = @Fast.Libm.F32.remquoWith := by
  funext a b
  exact Prod.ext (congrArg IEEEFloat.F32.lift (remGen_eq' true a.toBits b.toBits).symm)
    (IEEEFloat.Fast.Libm.remquoQuot_eq (f := Format.binary32) 3 a.toBits b.toBits).symm
@[csimp] theorem frexpWith_eq_fast : @frexpWith = @Fast.Libm.F32.frexpWith := by
  funext a
  exact (congrArg (fun r => (IEEEFloat.F32.lift r.1, r.2)) (IEEEFloat.Fast.Libm.frexp_eq (aarch64Policy Env.default) Format.binary32 (C.flushOutput_default Format.binary32) rfl a.toBits)).symm
@[csimp] theorem scalbnWith_eq_fast : @scalbnWith = @Fast.Libm.F32.scalbnWith := by
  funext rm a n
  exact congrArg IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.scalbn_eq (aarch64Policy Env.default) Format.binary32 (by decide) (C.flushOutput_default Format.binary32) rfl rm a.toBits n).symm
@[csimp] theorem ilogbWith_eq_fast : @ilogbWith = @Fast.Libm.F32.ilogbWith := by
  funext a
  exact (congrArg (fun r => (Int32.ofInt r.1, r.2)) (IEEEFloat.Fast.Libm.ilogb_eq (f := Format.binary32) C.ilogbConsts a.toBits)).symm
@[csimp] theorem logbWith_eq_fast : @logbWith = @Fast.Libm.F32.logbWith := by
  funext a; exact congrArg IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.logb_eq (aarch64Policy Env.default) Format.binary32 (C.flushOutput_default Format.binary32) rfl a.toBits).symm
@[csimp] theorem nextafterWith_eq_fast : @nextafterWith = @Fast.Libm.F32.nextafterWith := by
  funext a b; exact congrArg IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.nextafter_eq (f := Format.binary32) (aarch64Policy Env.default) cmpKeyB hcmp a.toBits b.toBits).symm
@[csimp] theorem nexttowardWith_eq_fast : @nexttowardWith = @Fast.Libm.F32.nexttowardWith := by
  funext a b; exact congrArg IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.nexttoward_eq (f := Format.binary32) (g := Format.binary128) (aarch64Policy Env.default) _ a.toBits b.toBits).symm
@[csimp] theorem fdimWith_eq_fast : @fdimWith = @Fast.Libm.F32.fdimWith := by
  funext rm a b
  exact congrArg IEEEFloat.F32.lift (IEEEFloat.Fast.Libm.fdim_eq (f := Format.binary32) (aarch64Policy Env.default) cmpKeyB hcmp _ _ (fun _ _ => rfl) a.toBits b.toBits).symm

end F32
end Libm

namespace C
namespace Single

/-- `fmodf(x, y)` with its flags (7.12.10.1). -/
def fmodWith (a b : T) : T × Flags := Libm.F32.fmodWith a b
/-- `remainderf(x, y)` with its flags (7.12.10.2). -/
def remainderWith (a b : T) : T × Flags := Libm.F32.remainderWith a b
/-- `remquof(x, y, &q)` with its flags (7.12.10.3). -/
def remquoWith (a b : T) : (T × Flags) × Int := Libm.F32.remquoWith a b
/-- `frexpf(x, &e)` with its flags (7.12.6.4). -/
def frexpWith (a : T) : (T × Flags) × Int := Libm.F32.frexpWith a
/-- `ldexpf(x, n)` in mode `rm` with its flags (7.12.6.6). -/
def ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := Libm.F32.scalbnWith rm a n.toInt
/-- `scalbnf(x, n)` in mode `rm` with its flags (7.12.6.13). -/
def scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := Libm.F32.scalbnWith rm a n.toInt
/-- `scalblnf(x, n)` in mode `rm` with its flags (7.12.6.13). -/
def scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags := Libm.F32.scalbnWith rm a n.toInt
/-- `ilogbf(x)` with its flags (7.12.6.5). -/
def ilogbWith (a : T) : Int32 × Flags := Libm.F32.ilogbWith a
/-- `logbf(x)` with its flags (7.12.6.11). -/
def logbWith (a : T) : T × Flags := Libm.F32.logbWith a
/-- `nextafterf(x, y)` with its flags (7.12.11.3). -/
def nextafterWith (a b : T) : T × Flags := Libm.F32.nextafterWith a b
/-- `nexttowardf(x, y)` with its flags (7.12.11.4), `y` a `long double`. -/
def nexttowardWith (a : T) (b : IEEEFloat.F128) : T × Flags := Libm.F32.nexttowardWith a b
/-- `fdimf(x, y)` in mode `rm` with its flags (7.12.12.1). -/
def fdimWith (rm : RoundingMode) (a b : T) : T × Flags := Libm.F32.fdimWith rm a b

/-- `fmodf(x, y)`. -/
def fmod (a b : T) : T := (fmodWith a b).1
/-- `remainderf(x, y)`. -/
def remainder (a b : T) : T := (remainderWith a b).1
/-- `remquof(x, y, &q)`: the remainder and `q`. -/
def remquo (a b : T) : T × Int := let r := remquoWith a b; (r.1.1, r.2)
/-- `frexpf(x, &e)`: the fraction and `e`. -/
def frexp (a : T) : T × Int := let r := frexpWith a; (r.1.1, r.2)
/-- `ldexpf(x, n)`. -/
def ldexp (a : T) (n : Int32) : T := (ldexpWith .nearestEven a n).1
/-- `scalbnf(x, n)`. -/
def scalbn (a : T) (n : Int32) : T := (scalbnWith .nearestEven a n).1
/-- `scalblnf(x, n)`. -/
def scalbln (a : T) (n : Int64) : T := (scalblnWith .nearestEven a n).1
/-- `ilogbf(x)`. -/
def ilogb (a : T) : Int32 := (ilogbWith a).1
/-- `logbf(x)`. -/
def logb (a : T) : T := (logbWith a).1
/-- `nextafterf(x, y)`. -/
def nextafter (a b : T) : T := (nextafterWith a b).1
/-- `nexttowardf(x, y)`. -/
def nexttoward (a : T) (b : IEEEFloat.F128) : T := (nexttowardWith a b).1
/-- `fdimf(x, y)`. -/
def fdim (a b : T) : T := (fdimWith .nearestEven a b).1

/-! ### The results are permitted -/

private theorem hf : Format.binary32.WF := by decide
private theorem bits (r : Bits Format.binary32) : (IEEEFloat.F32.ofBits r).toBits = r := IEEEFloat.F32.toBits_ofBits r

theorem fmod_permitted (a b : T) :
    IEEEFloat.C.FmodPermitted (f := Format.binary32) a.toBits b.toBits (fmod a b).toBits := by
  have e : fmod a b = IEEEFloat.F32.ofBits (IEEEFloat.C.fmod (f := Format.binary32) (aarch64Policy Env.default) a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.fmod_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem remainder_permitted (a b : T) :
    IEEEFloat.C.RemainderPermitted (f := Format.binary32) a.toBits b.toBits (remainder a b).toBits := by
  have e : remainder a b =
      IEEEFloat.F32.ofBits (IEEEFloat.C.remainder (f := Format.binary32) (aarch64Policy Env.default) a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.remainder_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem remquo_permitted (a b : T) :
    IEEEFloat.C.RemquoPermitted (f := Format.binary32) a.toBits b.toBits (remquo a b).1.toBits (remquo a b).2 := by
  have e : remquo a b = (IEEEFloat.F32.ofBits (IEEEFloat.C.remainder (f := Format.binary32) (aarch64Policy Env.default) a.toBits b.toBits).1,
      IEEEFloat.C.remquoQuot (f := Format.binary32) 3 a.toBits b.toBits) := rfl
  rw [e, bits]; exact IEEEFloat.C.remquo_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem frexp_permitted (a : T) :
    IEEEFloat.C.FrexpPermitted (f := Format.binary32) a.toBits (frexp a).1.toBits (frexp a).2 := by
  have e : frexp a = (IEEEFloat.F32.ofBits (IEEEFloat.C.frexp (f := Format.binary32) (aarch64Policy Env.default) a.toBits).1.1,
      (IEEEFloat.C.frexp (f := Format.binary32) (aarch64Policy Env.default) a.toBits).2) := rfl
  rw [e, bits]; exact IEEEFloat.C.frexp_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _
theorem ldexp_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary32) a.toBits n.toInt (ldexp a n).toBits := by
  have e : ldexp a n =
      IEEEFloat.F32.ofBits (IEEEFloat.C.scalbn (f := Format.binary32) (aarch64Policy Env.default) .nearestEven a.toBits n.toInt).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.scalbn_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem scalbn_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary32) a.toBits n.toInt (scalbn a n).toBits := by
  have e : scalbn a n =
      IEEEFloat.F32.ofBits (IEEEFloat.C.scalbn (f := Format.binary32) (aarch64Policy Env.default) .nearestEven a.toBits n.toInt).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.scalbn_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem scalbln_permitted (a : T) (n : Int64) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary32) a.toBits n.toInt (scalbln a n).toBits := by
  have e : scalbln a n =
      IEEEFloat.F32.ofBits (IEEEFloat.C.scalbn (f := Format.binary32) (aarch64Policy Env.default) .nearestEven a.toBits n.toInt).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.scalbn_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _ _
theorem logb_permitted (a : T) : IEEEFloat.C.LogbPermitted (f := Format.binary32) a.toBits (logb a).toBits := by
  have e : logb a = IEEEFloat.F32.ofBits (IEEEFloat.C.logb (f := Format.binary32) (aarch64Policy Env.default) a.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.logb_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet C.flushOutput_default hf _
theorem nextafter_permitted (a b : T) :
    IEEEFloat.C.NextafterPermitted (f := Format.binary32) a.toBits b.toBits (nextafter a b).toBits := by
  have e : nextafter a b =
      IEEEFloat.F32.ofBits (IEEEFloat.C.nextafter (f := Format.binary32) (aarch64Policy Env.default) a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.nextafter_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet hf _ _
theorem nexttoward_permitted (a : T) (b : IEEEFloat.F128) :
    IEEEFloat.C.NexttowardPermitted (f := Format.binary32) (g := Format.binary128) a.toBits b.toBits (nexttoward a b).toBits := by
  have e : nexttoward a b = IEEEFloat.F32.ofBits
      (IEEEFloat.C.nexttoward (f := Format.binary32) (g := Format.binary128) (aarch64Policy Env.default) (convertNaN false Format.binary128 Format.binary32) a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.nexttoward_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet hf _ (fun y _ => IEEEFloat.C.isNaN_of_isQNaN (convertNaN_isQNaN hf false y)) _ _
theorem fdim_permitted (a b : T) :
    IEEEFloat.C.FdimPermitted (f := Format.binary32) a.toBits b.toBits (fdim a b).toBits := by
  have e : fdim a b = IEEEFloat.F32.ofBits
      (IEEEFloat.C.fdim (f := Format.binary32) (aarch64Policy Env.default) (Spec.sub (aarch64Policy Env.default) Format.binary32 .nearestEven) a.toBits b.toBits).1 := rfl
  rw [e, bits]
  exact IEEEFloat.C.fdim_permitted (aarch64Policy Env.default) (aarch64Policy_nan_lawful Env.default) C.default_nan_quiet hf _
    (fun x y hx hy hc => IEEEFloat.C.sub_gt (aarch64Policy Env.default) C.default_sameRounding (aarch64Policy_nan_lawful Env.default) hf x y hx hy hc) _ _
theorem ilogb_permitted (a : T) :
    IEEEFloat.C.IlogbPermitted (f := Format.binary32) a.toBits (ilogb a).toInt :=
  IEEEFloat.C.ilogb_int32_permitted C.ilogbConsts (Or.inl rfl) (Or.inl rfl) hf (by decide) _

end Single
end C

namespace Libm
namespace F128

/-- `fmod(x, y)` with its flags (C11 7.12.10.1, F.10.7.1). -/
def fmodWith (a b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.C.fmod (f := Format.binary128) F128.f128Policy a.toBits b.toBits)
/-- `remainder(x, y)` with its flags (7.12.10.2, F.10.7.2). -/
def remainderWith (a b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.C.remainder (f := Format.binary128) F128.f128Policy a.toBits b.toBits)
/-- `remquo(x, y, &q)` with its flags (7.12.10.3, F.10.7.3). -/
def remquoWith (a b : IEEEFloat.F128) : (IEEEFloat.F128 × Flags) × Int :=
  let r := IEEEFloat.C.remquo (f := Format.binary128) F128.f128Policy 3 a.toBits b.toBits
  (IEEEFloat.F128.lift r.1, r.2)
/-- `frexp(x, &e)` with its flags (7.12.6.4, F.10.3.4). -/
def frexpWith (a : IEEEFloat.F128) : (IEEEFloat.F128 × Flags) × Int :=
  let r := IEEEFloat.C.frexp (f := Format.binary128) F128.f128Policy a.toBits
  (IEEEFloat.F128.lift r.1, r.2)
/-- `scalbn(x, n)`, `scalbln` and `ldexp` in mode `rm` with their flags
(7.12.6.13, 7.12.6.6, F.10.3.13). -/
def scalbnWith (rm : RoundingMode) (a : IEEEFloat.F128) (n : Int) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.C.scalbn (f := Format.binary128) F128.f128Policy rm a.toBits n)
/-- `ilogb(x)` with its flags (7.12.6.5, F.10.3.5). -/
def ilogbWith (a : IEEEFloat.F128) : Int32 × Flags :=
  let r := IEEEFloat.C.ilogb (f := Format.binary128) C.ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
/-- `logb(x)` with its flags (7.12.6.11, F.10.3.11). -/
def logbWith (a : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.C.logb (f := Format.binary128) F128.f128Policy a.toBits)
/-- `nextafter(x, y)` with its flags (7.12.11.3, F.10.8.3). -/
def nextafterWith (a b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.C.nextafter (f := Format.binary128) F128.f128Policy a.toBits b.toBits)
/-- `nexttoward(x, y)` with its flags (7.12.11.4, F.10.8.4), `y` a binary128
`long double`. -/
def nexttowardWith (a : IEEEFloat.F128) (b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.C.nexttoward (f := Format.binary128) (g := Format.binary128) F128.f128Policy (convertNaN false Format.binary128 Format.binary128) a.toBits b.toBits)
/-- `fdim(x, y)` in mode `rm` with its flags (7.12.12.1, F.10.9.1). -/
def fdimWith (rm : RoundingMode) (a b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.C.fdim (f := Format.binary128) F128.f128Policy (Spec.sub F128.f128Policy Format.binary128 rm) a.toBits b.toBits)

end F128
end Libm

namespace F128.Fast.Libm

/-- The integer `fmod` (`IEEEFloat.Fast.Libm.remGen`). -/
def fmodWith (a b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.remGen (f := Format.binary128) .beforeRounding (fun a b => selectNaN false [a, b]) (F128.Fast.dfltG Format.binary128) false a.toBits b.toBits)
/-- The integer `remainder`. -/
def remainderWith (a b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.remGen (f := Format.binary128) .beforeRounding (fun a b => selectNaN false [a, b]) (F128.Fast.dfltG Format.binary128) true a.toBits b.toBits)
/-- The integer `remquo`. -/
def remquoWith (a b : IEEEFloat.F128) : (IEEEFloat.F128 × Flags) × Int :=
  (IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.remGen (f := Format.binary128) .beforeRounding (fun a b => selectNaN false [a, b]) (F128.Fast.dfltG Format.binary128) true a.toBits b.toBits),
   IEEEFloat.Fast.Libm.remquoQuot (f := Format.binary128) 3 a.toBits b.toBits)
/-- The integer `frexp`. -/
def frexpWith (a : IEEEFloat.F128) : (IEEEFloat.F128 × Flags) × Int :=
  let r := IEEEFloat.Fast.Libm.frexp (f := Format.binary128) .beforeRounding (fun a => selectNaN false [a]) a.toBits
  (IEEEFloat.F128.lift r.1, r.2)
/-- The integer `scalbn`. -/
def scalbnWith (rm : RoundingMode) (a : IEEEFloat.F128) (n : Int) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.scalbn (f := Format.binary128) .beforeRounding (fun a => selectNaN false [a]) rm a.toBits n)
/-- The integer `ilogb`. -/
def ilogbWith (a : IEEEFloat.F128) : Int32 × Flags :=
  let r := IEEEFloat.Fast.Libm.ilogb (f := Format.binary128) C.ilogbConsts a.toBits
  (Int32.ofInt r.1, r.2)
/-- The integer `logb`. -/
def logbWith (a : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.logb (f := Format.binary128) .beforeRounding (fun a => selectNaN false [a]) a.toBits)
/-- The integer `nextafter`. -/
def nextafterWith (a b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.nextafter (f := Format.binary128) (fun a b => selectNaN false [a, b]) cmpKeyB a.toBits b.toBits)
/-- The integer `nexttoward`. -/
def nexttowardWith (a : IEEEFloat.F128) (b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.nexttoward (f := Format.binary128) (fun a => selectNaN false [a]) (fun a b => selectNaN false [a, b]) (convertNaN false Format.binary128 Format.binary128) a.toBits b.toBits)
/-- The integer `fdim`. -/
def fdimWith (rm : RoundingMode) (a b : IEEEFloat.F128) : IEEEFloat.F128 × Flags :=
  IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.fdim (f := Format.binary128) (fun a b => selectNaN false [a, b]) cmpKeyB (fun x y => let r := AArch64Float.F128.subWith rm (IEEEFloat.F128.ofBits x) (IEEEFloat.F128.ofBits y); (r.1.toBits, r.2)) a.toBits b.toBits)

end F128.Fast.Libm

namespace Libm
namespace F128

private theorem hcmp : ∀ a b : Bits Format.binary128, cmpKeyB a b = Spec.cmp Format.binary128 a b :=
  fun a b => (cmpKeyB_eq (by decide) a b).trans (IEEEFloat.Ref.cmp_eq_spec _ a b)

private theorem remGen_eq' (near : Bool) (a b : Bits Format.binary128) :
    IEEEFloat.Fast.Libm.remGen (f := Format.binary128) .beforeRounding (fun a b => selectNaN false [a, b]) (F128.Fast.dfltG Format.binary128) near a b = IEEEFloat.C.remGen F128.f128Policy near a b := by
  rw [F128.Fast.dfltG_eq]
  exact IEEEFloat.Fast.Libm.remGen_eq F128.f128Policy Format.binary128 rfl rfl near a b

@[csimp] theorem fmodWith_eq_fast : @fmodWith = @F128.Fast.Libm.fmodWith := by
  funext a b; exact congrArg IEEEFloat.F128.lift (remGen_eq' false a.toBits b.toBits).symm
@[csimp] theorem remainderWith_eq_fast : @remainderWith = @F128.Fast.Libm.remainderWith := by
  funext a b; exact congrArg IEEEFloat.F128.lift (remGen_eq' true a.toBits b.toBits).symm
@[csimp] theorem remquoWith_eq_fast : @remquoWith = @F128.Fast.Libm.remquoWith := by
  funext a b
  exact Prod.ext (congrArg IEEEFloat.F128.lift (remGen_eq' true a.toBits b.toBits).symm)
    (IEEEFloat.Fast.Libm.remquoQuot_eq (f := Format.binary128) 3 a.toBits b.toBits).symm
@[csimp] theorem frexpWith_eq_fast : @frexpWith = @F128.Fast.Libm.frexpWith := by
  funext a
  exact (congrArg (fun r => (IEEEFloat.F128.lift r.1, r.2)) (IEEEFloat.Fast.Libm.frexp_eq F128.f128Policy Format.binary128 rfl rfl a.toBits)).symm
@[csimp] theorem scalbnWith_eq_fast : @scalbnWith = @F128.Fast.Libm.scalbnWith := by
  funext rm a n
  exact congrArg IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.scalbn_eq F128.f128Policy Format.binary128 (by decide) rfl rfl rm a.toBits n).symm
@[csimp] theorem ilogbWith_eq_fast : @ilogbWith = @F128.Fast.Libm.ilogbWith := by
  funext a
  exact (congrArg (fun r => (Int32.ofInt r.1, r.2)) (IEEEFloat.Fast.Libm.ilogb_eq (f := Format.binary128) C.ilogbConsts a.toBits)).symm
@[csimp] theorem logbWith_eq_fast : @logbWith = @F128.Fast.Libm.logbWith := by
  funext a; exact congrArg IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.logb_eq F128.f128Policy Format.binary128 rfl rfl a.toBits).symm
@[csimp] theorem nextafterWith_eq_fast : @nextafterWith = @F128.Fast.Libm.nextafterWith := by
  funext a b; exact congrArg IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.nextafter_eq (f := Format.binary128) F128.f128Policy cmpKeyB hcmp a.toBits b.toBits).symm
@[csimp] theorem nexttowardWith_eq_fast : @nexttowardWith = @F128.Fast.Libm.nexttowardWith := by
  funext a b; exact congrArg IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.nexttoward_eq (f := Format.binary128) (g := Format.binary128) F128.f128Policy _ a.toBits b.toBits).symm
@[csimp] theorem fdimWith_eq_fast : @fdimWith = @F128.Fast.Libm.fdimWith := by
  funext rm a b
  exact congrArg IEEEFloat.F128.lift (IEEEFloat.Fast.Libm.fdim_eq (f := Format.binary128) F128.f128Policy cmpKeyB hcmp _ _ (fun x y => by
    have hx : (IEEEFloat.F128.ofBits x).toBits = x := IEEEFloat.F128.toBits_ofBits x
    have hy : (IEEEFloat.F128.ofBits y).toBits = y := IEEEFloat.F128.toBits_ofBits y
    simp only [AArch64Float.F128.subWith, IEEEFloat.F128.lift, IEEEFloat.F128.toBits_ofBits, hx, hy] <;> rfl) a.toBits b.toBits).symm

end F128
end Libm

namespace C
namespace LongDouble

/-- `fmodl(x, y)` with its flags (7.12.10.1). -/
def fmodWith (a b : T) : T × Flags := Libm.F128.fmodWith a b
/-- `remainderl(x, y)` with its flags (7.12.10.2). -/
def remainderWith (a b : T) : T × Flags := Libm.F128.remainderWith a b
/-- `remquol(x, y, &q)` with its flags (7.12.10.3). -/
def remquoWith (a b : T) : (T × Flags) × Int := Libm.F128.remquoWith a b
/-- `frexpl(x, &e)` with its flags (7.12.6.4). -/
def frexpWith (a : T) : (T × Flags) × Int := Libm.F128.frexpWith a
/-- `ldexpl(x, n)` in mode `rm` with its flags (7.12.6.6). -/
def ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := Libm.F128.scalbnWith rm a n.toInt
/-- `scalbnl(x, n)` in mode `rm` with its flags (7.12.6.13). -/
def scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := Libm.F128.scalbnWith rm a n.toInt
/-- `scalblnl(x, n)` in mode `rm` with its flags (7.12.6.13). -/
def scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags := Libm.F128.scalbnWith rm a n.toInt
/-- `ilogbl(x)` with its flags (7.12.6.5). -/
def ilogbWith (a : T) : Int32 × Flags := Libm.F128.ilogbWith a
/-- `logbl(x)` with its flags (7.12.6.11). -/
def logbWith (a : T) : T × Flags := Libm.F128.logbWith a
/-- `nextafterl(x, y)` with its flags (7.12.11.3). -/
def nextafterWith (a b : T) : T × Flags := Libm.F128.nextafterWith a b
/-- `nexttowardl(x, y)` with its flags (7.12.11.4), `y` a `long double`. -/
def nexttowardWith (a : T) (b : IEEEFloat.F128) : T × Flags := Libm.F128.nexttowardWith a b
/-- `fdiml(x, y)` in mode `rm` with its flags (7.12.12.1). -/
def fdimWith (rm : RoundingMode) (a b : T) : T × Flags := Libm.F128.fdimWith rm a b

/-- `fmodl(x, y)`. -/
def fmod (a b : T) : T := (fmodWith a b).1
/-- `remainderl(x, y)`. -/
def remainder (a b : T) : T := (remainderWith a b).1
/-- `remquol(x, y, &q)`: the remainder and `q`. -/
def remquo (a b : T) : T × Int := let r := remquoWith a b; (r.1.1, r.2)
/-- `frexpl(x, &e)`: the fraction and `e`. -/
def frexp (a : T) : T × Int := let r := frexpWith a; (r.1.1, r.2)
/-- `ldexpl(x, n)`. -/
def ldexp (a : T) (n : Int32) : T := (ldexpWith .nearestEven a n).1
/-- `scalbnl(x, n)`. -/
def scalbn (a : T) (n : Int32) : T := (scalbnWith .nearestEven a n).1
/-- `scalblnl(x, n)`. -/
def scalbln (a : T) (n : Int64) : T := (scalblnWith .nearestEven a n).1
/-- `ilogbl(x)`. -/
def ilogb (a : T) : Int32 := (ilogbWith a).1
/-- `logbl(x)`. -/
def logb (a : T) : T := (logbWith a).1
/-- `nextafterl(x, y)`. -/
def nextafter (a b : T) : T := (nextafterWith a b).1
/-- `nexttowardl(x, y)`. -/
def nexttoward (a : T) (b : IEEEFloat.F128) : T := (nexttowardWith a b).1
/-- `fdiml(x, y)`. -/
def fdim (a b : T) : T := (fdimWith .nearestEven a b).1

/-! ### The results are permitted -/

private theorem hf : Format.binary128.WF := by decide
private theorem bits (r : Bits Format.binary128) : (IEEEFloat.F128.ofBits r).toBits = r := IEEEFloat.F128.toBits_ofBits r

theorem fmod_permitted (a b : T) :
    IEEEFloat.C.FmodPermitted (f := Format.binary128) a.toBits b.toBits (fmod a b).toBits := by
  have e : fmod a b = IEEEFloat.F128.ofBits (IEEEFloat.C.fmod (f := Format.binary128) F128.f128Policy a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.fmod_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet (fun _ => rfl) hf _ _
theorem remainder_permitted (a b : T) :
    IEEEFloat.C.RemainderPermitted (f := Format.binary128) a.toBits b.toBits (remainder a b).toBits := by
  have e : remainder a b =
      IEEEFloat.F128.ofBits (IEEEFloat.C.remainder (f := Format.binary128) F128.f128Policy a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.remainder_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet (fun _ => rfl) hf _ _
theorem remquo_permitted (a b : T) :
    IEEEFloat.C.RemquoPermitted (f := Format.binary128) a.toBits b.toBits (remquo a b).1.toBits (remquo a b).2 := by
  have e : remquo a b = (IEEEFloat.F128.ofBits (IEEEFloat.C.remainder (f := Format.binary128) F128.f128Policy a.toBits b.toBits).1,
      IEEEFloat.C.remquoQuot (f := Format.binary128) 3 a.toBits b.toBits) := rfl
  rw [e, bits]; exact IEEEFloat.C.remquo_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet (fun _ => rfl) hf _ _
theorem frexp_permitted (a : T) :
    IEEEFloat.C.FrexpPermitted (f := Format.binary128) a.toBits (frexp a).1.toBits (frexp a).2 := by
  have e : frexp a = (IEEEFloat.F128.ofBits (IEEEFloat.C.frexp (f := Format.binary128) F128.f128Policy a.toBits).1.1,
      (IEEEFloat.C.frexp (f := Format.binary128) F128.f128Policy a.toBits).2) := rfl
  rw [e, bits]; exact IEEEFloat.C.frexp_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet (fun _ => rfl) hf _
theorem ldexp_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary128) a.toBits n.toInt (ldexp a n).toBits := by
  have e : ldexp a n =
      IEEEFloat.F128.ofBits (IEEEFloat.C.scalbn (f := Format.binary128) F128.f128Policy .nearestEven a.toBits n.toInt).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.scalbn_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet (fun _ => rfl) hf _ _
theorem scalbn_permitted (a : T) (n : Int32) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary128) a.toBits n.toInt (scalbn a n).toBits := by
  have e : scalbn a n =
      IEEEFloat.F128.ofBits (IEEEFloat.C.scalbn (f := Format.binary128) F128.f128Policy .nearestEven a.toBits n.toInt).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.scalbn_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet (fun _ => rfl) hf _ _
theorem scalbln_permitted (a : T) (n : Int64) :
    IEEEFloat.C.ScalbnPermitted (f := Format.binary128) a.toBits n.toInt (scalbln a n).toBits := by
  have e : scalbln a n =
      IEEEFloat.F128.ofBits (IEEEFloat.C.scalbn (f := Format.binary128) F128.f128Policy .nearestEven a.toBits n.toInt).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.scalbn_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet (fun _ => rfl) hf _ _
theorem logb_permitted (a : T) : IEEEFloat.C.LogbPermitted (f := Format.binary128) a.toBits (logb a).toBits := by
  have e : logb a = IEEEFloat.F128.ofBits (IEEEFloat.C.logb (f := Format.binary128) F128.f128Policy a.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.logb_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet (fun _ => rfl) hf _
theorem nextafter_permitted (a b : T) :
    IEEEFloat.C.NextafterPermitted (f := Format.binary128) a.toBits b.toBits (nextafter a b).toBits := by
  have e : nextafter a b =
      IEEEFloat.F128.ofBits (IEEEFloat.C.nextafter (f := Format.binary128) F128.f128Policy a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.nextafter_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet hf _ _
theorem nexttoward_permitted (a : T) (b : IEEEFloat.F128) :
    IEEEFloat.C.NexttowardPermitted (f := Format.binary128) (g := Format.binary128) a.toBits b.toBits (nexttoward a b).toBits := by
  have e : nexttoward a b = IEEEFloat.F128.ofBits
      (IEEEFloat.C.nexttoward (f := Format.binary128) (g := Format.binary128) F128.f128Policy (convertNaN false Format.binary128 Format.binary128) a.toBits b.toBits).1 := rfl
  rw [e, bits]; exact IEEEFloat.C.nexttoward_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet hf _ (fun y _ => IEEEFloat.C.isNaN_of_isQNaN (convertNaN_isQNaN hf false y)) _ _
theorem fdim_permitted (a b : T) :
    IEEEFloat.C.FdimPermitted (f := Format.binary128) a.toBits b.toBits (fdim a b).toBits := by
  have e : fdim a b = IEEEFloat.F128.ofBits
      (IEEEFloat.C.fdim (f := Format.binary128) F128.f128Policy (Spec.sub F128.f128Policy Format.binary128 .nearestEven) a.toBits b.toBits).1 := rfl
  rw [e, bits]
  exact IEEEFloat.C.fdim_permitted F128.f128Policy F128.f128Policy_nan_lawful C.f128_nan_quiet hf _
    (fun x y hx hy hc => IEEEFloat.C.sub_gt F128.f128Policy C.f128_sameRounding F128.f128Policy_nan_lawful hf x y hx hy hc) _ _
theorem ilogb_permitted (a : T) :
    IEEEFloat.C.IlogbPermitted (f := Format.binary128) a.toBits (ilogb a).toInt :=
  IEEEFloat.C.ilogb_int32_permitted C.ilogbConsts (Or.inl rfl) (Or.inl rfl) hf (by decide) _

end LongDouble
end C

end AArch64Float
