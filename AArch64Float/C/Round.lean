/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.Basic
public import AArch64Float.C.LongDouble.Basic
public import AArch64Float.RoundInt
public import AArch64Float.F128.RoundInt
public import AArch64Float.Theory.Policy
public import AArch64Float.Theory.QuietNaN
public import AArch64Float.F128.Theory
public import IEEEFloat.C.Round

open IEEEFloat

@[expose] public section

/-!
# Rounding to integers in the C view on AArch64

`rint`, `nearbyint`, `trunc`, `floor`, `ceil`, `round`, `roundeven`,
`lrint` and `llrint` (C11 7.12.9, F.10.6) at `double`, `float` and
`long double`.  At `double` and `float` each rounding function is one
`FRINT*` instruction (Arm ARM, the `FRINT*` pages):

| function    | instruction | direction       |
|-------------|-------------|-----------------|
| `rint`      | `frintx`    | `FPCR.RMode`, IXC |
| `nearbyint` | `frinti`    | `FPCR.RMode`    |
| `trunc`     | `frintz`    | toward zero     |
| `floor`     | `frintm`    | down            |
| `ceil`      | `frintp`    | up              |
| `round`     | `frinta`    | ties away       |
| `roundeven` | `frintn`    | ties to even    |

`lrint` and `llrint` (both 64-bit) are `frintx` followed by `fcvtzs` to an
`X` register, the flags of the two together.  `long double` is binary128,
computed in software: each function is `F128.roundIntegralWith` in its
direction (inexact for `rintl` only), and `lrintl` is `rintl` followed by
the truncating conversion `F128.truncInt64With`.

Each function has a form `fWith rm a` returning the result and the flags
under the rounding direction `rm`, and `f a` in round to nearest.  The
theorems `…_permitted` say that each result and its flags are permitted
(`IEEEFloat/C/Round.lean`).
-/

namespace AArch64Float
namespace C

open IEEEFloat.C (RoundFn RoundPermitted LrintPermitted QuietsQNaN)

variable {f : Format}

theorem quietsQNaN (hf : f.WF) : QuietsQNaN (aarch64Policy Env.default) f := by
  intro a hn hs
  refine ⟨Bits.quiet a, ?_, quiet_isQNaN hf hn⟩
  show selectNaN false [a] = _
  simp [selectNaN, List.find?, hn, hs, processNaN]

theorem quietsQNaN128 : QuietsQNaN F128.f128Policy Format.binary128 := by
  intro a hn hs
  refine ⟨Bits.quiet a, ?_, quiet_isQNaN (by decide) hn⟩
  show selectNaN false [a] = _
  simp [selectNaN, List.find?, hn, hs, processNaN]

namespace Double

/-- `rint`: `frintx`. -/
def rintWith (rm : RoundingMode) (a : T) : T × Flags := F64.frintxWith rm a
@[inherit_doc rintWith] def rint (a : T) : T := (rintWith .nearestEven a).1
/-- `nearbyint`: `frinti`. -/
def nearbyintWith (rm : RoundingMode) (a : T) : T × Flags := F64.frintiWith rm a
@[inherit_doc nearbyintWith] def nearbyint (a : T) : T := (nearbyintWith .nearestEven a).1
/-- `trunc`: `frintz`. -/
def truncWith (_rm : RoundingMode) (a : T) : T × Flags := F64.frintzWith a
@[inherit_doc truncWith] def trunc (a : T) : T := (truncWith .nearestEven a).1
/-- `floor`: `frintm`. -/
def floorWith (_rm : RoundingMode) (a : T) : T × Flags := F64.frintmWith a
@[inherit_doc floorWith] def floor (a : T) : T := (floorWith .nearestEven a).1
/-- `ceil`: `frintp`. -/
def ceilWith (_rm : RoundingMode) (a : T) : T × Flags := F64.frintpWith a
@[inherit_doc ceilWith] def ceil (a : T) : T := (ceilWith .nearestEven a).1
/-- `round`: `frinta`. -/
def roundWith (_rm : RoundingMode) (a : T) : T × Flags := F64.frintaWith a
@[inherit_doc roundWith] def round (a : T) : T := (roundWith .nearestEven a).1
/-- `roundeven`: `frintn`. -/
def roundevenWith (_rm : RoundingMode) (a : T) : T × Flags := F64.frintnWith a
@[inherit_doc roundevenWith] def roundeven (a : T) : T := (roundevenWith .nearestEven a).1
/-- `lrint`: `frintx`, then `fcvtzs` to an `X` register. -/
def lrintWith (rm : RoundingMode) (a : T) : Int64 × Flags :=
  let r := F64.frintxWith rm a
  let c := F64.cvtzs64With r.1
  (c.1, r.2 ||| c.2)
@[inherit_doc lrintWith] def lrint (a : T) : Int64 := (lrintWith .nearestEven a).1
/-- `llrint`: as `lrint`. -/
def llrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := lrintWith rm a
@[inherit_doc llrintWith] def llrint (a : T) : Int64 := (llrintWith .nearestEven a).1

/-- The rounding functions, with the function each one is. -/
def roundFns : List (IEEEFloat.C.RoundFn × (RoundingMode → T → T × Flags)) :=
  [(.rint, rintWith), (.nearbyint, nearbyintWith), (.floor, floorWith), (.ceil, ceilWith),
   (.trunc, truncWith), (.roundeven, roundevenWith), (.round, roundWith)]

theorem round_permitted (rm : RoundingMode) (fn : RoundFn) (g : RoundingMode → T → T × Flags)
    (h : (fn, g) ∈ roundFns) (a : T) :
    RoundPermitted (f := Format.binary64) fn rm a.toBits (g rm a).1.toBits (g rm a).2 := by
  have key := fun fn => IEEEFloat.C.roundIntegral_permitted (aarch64Policy Env.default)
    (f := Format.binary64) (by decide) (by decide) rfl (aarch64Policy_nan_lawful _) (quietsQNaN (by decide))
    fn rm a.toBits
  simp only [roundFns, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  all_goals exact key _

theorem lrint_permitted (rm : RoundingMode) (a : T) :
    LrintPermitted (f := Format.binary64) rm 64 a.toBits (lrintWith rm a).1.toBitVec (lrintWith rm a).2 := by
  have := IEEEFloat.C.lrint_comp_permitted (aarch64Policy Env.default) (f := Format.binary64) (by decide)
    (by decide) rfl (aarch64Policy_nan_lawful _) (quietsQNaN (by decide)) 64
    (fun b => by unfold aarch64Policy basePolicy saturate; exact ⟨rfl, rfl, rfl⟩) (by decide) rm a.toBits
  simpa [lrintWith, F64.frintxWith, F64.frintWith, F64.cvtzs64With, Spec.frint, Spec.toFixed,
    IEEEFloat.F64.lift] using this

theorem llrint_permitted (rm : RoundingMode) (a : T) :
    LrintPermitted (f := Format.binary64) rm 64 a.toBits (llrintWith rm a).1.toBitVec (llrintWith rm a).2 :=
  lrint_permitted rm a

end Double

namespace Single

/-- `rint`: `frintx`. -/
def rintWith (rm : RoundingMode) (a : T) : T × Flags := F32.frintxWith rm a
@[inherit_doc rintWith] def rint (a : T) : T := (rintWith .nearestEven a).1
/-- `nearbyint`: `frinti`. -/
def nearbyintWith (rm : RoundingMode) (a : T) : T × Flags := F32.frintiWith rm a
@[inherit_doc nearbyintWith] def nearbyint (a : T) : T := (nearbyintWith .nearestEven a).1
/-- `trunc`: `frintz`. -/
def truncWith (_rm : RoundingMode) (a : T) : T × Flags := F32.frintzWith a
@[inherit_doc truncWith] def trunc (a : T) : T := (truncWith .nearestEven a).1
/-- `floor`: `frintm`. -/
def floorWith (_rm : RoundingMode) (a : T) : T × Flags := F32.frintmWith a
@[inherit_doc floorWith] def floor (a : T) : T := (floorWith .nearestEven a).1
/-- `ceil`: `frintp`. -/
def ceilWith (_rm : RoundingMode) (a : T) : T × Flags := F32.frintpWith a
@[inherit_doc ceilWith] def ceil (a : T) : T := (ceilWith .nearestEven a).1
/-- `round`: `frinta`. -/
def roundWith (_rm : RoundingMode) (a : T) : T × Flags := F32.frintaWith a
@[inherit_doc roundWith] def round (a : T) : T := (roundWith .nearestEven a).1
/-- `roundeven`: `frintn`. -/
def roundevenWith (_rm : RoundingMode) (a : T) : T × Flags := F32.frintnWith a
@[inherit_doc roundevenWith] def roundeven (a : T) : T := (roundevenWith .nearestEven a).1
/-- `lrint`: `frintx`, then `fcvtzs` to an `X` register. -/
def lrintWith (rm : RoundingMode) (a : T) : Int64 × Flags :=
  let r := F32.frintxWith rm a
  let c := F32.cvtzs64With r.1
  (c.1, r.2 ||| c.2)
@[inherit_doc lrintWith] def lrint (a : T) : Int64 := (lrintWith .nearestEven a).1
/-- `llrint`: as `lrint`. -/
def llrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := lrintWith rm a
@[inherit_doc llrintWith] def llrint (a : T) : Int64 := (llrintWith .nearestEven a).1

/-- The rounding functions, with the function each one is. -/
def roundFns : List (IEEEFloat.C.RoundFn × (RoundingMode → T → T × Flags)) :=
  [(.rint, rintWith), (.nearbyint, nearbyintWith), (.floor, floorWith), (.ceil, ceilWith),
   (.trunc, truncWith), (.roundeven, roundevenWith), (.round, roundWith)]

theorem round_permitted (rm : RoundingMode) (fn : RoundFn) (g : RoundingMode → T → T × Flags)
    (h : (fn, g) ∈ roundFns) (a : T) :
    RoundPermitted (f := Format.binary32) fn rm a.toBits (g rm a).1.toBits (g rm a).2 := by
  have key := fun fn => IEEEFloat.C.roundIntegral_permitted (aarch64Policy Env.default)
    (f := Format.binary32) (by decide) (by decide) rfl (aarch64Policy_nan_lawful _) (quietsQNaN (by decide))
    fn rm a.toBits
  simp only [roundFns, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  all_goals exact key _

theorem lrint_permitted (rm : RoundingMode) (a : T) :
    LrintPermitted (f := Format.binary32) rm 64 a.toBits (lrintWith rm a).1.toBitVec (lrintWith rm a).2 := by
  have := IEEEFloat.C.lrint_comp_permitted (aarch64Policy Env.default) (f := Format.binary32) (by decide)
    (by decide) rfl (aarch64Policy_nan_lawful _) (quietsQNaN (by decide)) 64
    (fun b => by unfold aarch64Policy basePolicy saturate; exact ⟨rfl, rfl, rfl⟩) (by decide) rm a.toBits
  simpa [lrintWith, F32.frintxWith, F32.frintWith, F32.cvtzs64With, Spec.frint, Spec.toFixed,
    IEEEFloat.F32.lift] using this

theorem llrint_permitted (rm : RoundingMode) (a : T) :
    LrintPermitted (f := Format.binary32) rm 64 a.toBits (llrintWith rm a).1.toBitVec (llrintWith rm a).2 :=
  lrint_permitted rm a

end Single

namespace LongDouble

/-- `rintl`. -/
def rintWith (rm : RoundingMode) (a : T) : T × Flags := F128.roundIntegralWith rm true a
@[inherit_doc rintWith] def rint (a : T) : T := (rintWith .nearestEven a).1
/-- `nearbyintl`. -/
def nearbyintWith (rm : RoundingMode) (a : T) : T × Flags := F128.roundIntegralWith rm false a
@[inherit_doc nearbyintWith] def nearbyint (a : T) : T := (nearbyintWith .nearestEven a).1
/-- `truncl`. -/
def truncWith (_rm : RoundingMode) (a : T) : T × Flags := F128.roundIntegralWith .towardZero false a
@[inherit_doc truncWith] def trunc (a : T) : T := (truncWith .nearestEven a).1
/-- `floorl`. -/
def floorWith (_rm : RoundingMode) (a : T) : T × Flags := F128.roundIntegralWith .down false a
@[inherit_doc floorWith] def floor (a : T) : T := (floorWith .nearestEven a).1
/-- `ceill`. -/
def ceilWith (_rm : RoundingMode) (a : T) : T × Flags := F128.roundIntegralWith .up false a
@[inherit_doc ceilWith] def ceil (a : T) : T := (ceilWith .nearestEven a).1
/-- `roundl`. -/
def roundWith (_rm : RoundingMode) (a : T) : T × Flags := F128.roundIntegralWith .nearestAway false a
@[inherit_doc roundWith] def round (a : T) : T := (roundWith .nearestEven a).1
/-- `roundevenl`. -/
def roundevenWith (_rm : RoundingMode) (a : T) : T × Flags :=
  F128.roundIntegralWith .nearestEven false a
@[inherit_doc roundevenWith] def roundeven (a : T) : T := (roundevenWith .nearestEven a).1
/-- `lrintl`: the conversion to a 64-bit integer in the direction `rm`, as
one operation (C11 F.10.6.5): inexact when the integer differs from `a`;
out of range, invalid without inexact. -/
def lrintWith (rm : RoundingMode) (a : T) : Int64 × Flags :=
  let r := Spec.toInt F128.f128Policy F128.fmt rm true 64 a.toBits; (Int64.ofBitVec r.1, r.2)

/-- `lrintWith` on the compiled kernels: a finite operand is rounded to an
integral value and converted toward zero, keeping the rounding's inexact
flag only when the result is in range; a NaN or an infinity converts as
toward zero. -/
def lrintFast (rm : RoundingMode) (a : T) : Int64 × Flags :=
  if a.isFinite then
    let r := F128.roundIntegralWith rm true a
    let c := F128.truncInt64With r.1
    (c.1, if c.2.invalid then c.2 else r.2 ||| c.2)
  else F128.truncInt64With a

@[csimp] theorem lrintWith_eq_fast : @lrintWith = @lrintFast := by
  funext rm a
  unfold lrintWith lrintFast F128.truncInt64With
  cases ha : a.isFinite
  · rw [ite_eq_right (by simp)]
    have : Bits.isFinite (f := F128.fmt) a.toBits = false := ha
    rw [IEEEFloat.C.toInt_of_not_finite _ rfl rm true 64 _ this]
  · rw [ite_eq_left rfl]
    have : Bits.isFinite (f := F128.fmt) a.toBits = true := ha
    rw [IEEEFloat.C.toInt_finite_comp F128.f128Policy (by decide) (by decide) rfl
      F128.f128Policy_nan_lawful 64 (fun b c h => by simp [F128.f128Policy, F128.saturateSign, h])
      (fun b => rfl) rm _ this]
    simp

@[inherit_doc lrintWith] def lrint (a : T) : Int64 := (lrintWith .nearestEven a).1
/-- `llrintl`: as `lrintl`. -/
def llrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := lrintWith rm a
@[inherit_doc llrintWith] def llrint (a : T) : Int64 := (llrintWith .nearestEven a).1

/-- The rounding functions, with the function each one is. -/
def roundFns : List (IEEEFloat.C.RoundFn × (RoundingMode → T → T × Flags)) :=
  [(.rint, rintWith), (.nearbyint, nearbyintWith), (.floor, floorWith), (.ceil, ceilWith),
   (.trunc, truncWith), (.roundeven, roundevenWith), (.round, roundWith)]

theorem round_permitted (rm : RoundingMode) (fn : RoundFn) (g : RoundingMode → T → T × Flags)
    (h : (fn, g) ∈ roundFns) (a : T) :
    RoundPermitted (f := Format.binary128) fn rm a.toBits (g rm a).1.toBits (g rm a).2 := by
  have key := fun fn => IEEEFloat.C.roundIntegral_permitted F128.f128Policy
    (f := Format.binary128) (by decide) (by decide) rfl F128.f128Policy_nan_lawful quietsQNaN128
    fn rm a.toBits
  simp only [roundFns, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  all_goals
    simp only [rintWith, nearbyintWith, floorWith, ceilWith, truncWith, roundevenWith, roundWith,
      F128.roundIntegralWith_fst_toBits, F128.roundIntegralWith_snd]
    first
    | exact key .rint | exact key .nearbyint | exact key .floor | exact key .ceil
    | exact key .trunc | exact key .roundeven | exact key .round

theorem lrint_permitted (rm : RoundingMode) (a : T) :
    LrintPermitted (f := Format.binary128) rm 64 a.toBits (lrintWith rm a).1.toBitVec
      (lrintWith rm a).2 := by
  have := IEEEFloat.C.toInt_rm_permitted F128.f128Policy (f := Format.binary128) rfl 64
    (fun _ => ⟨rfl, rfl, rfl⟩) rm a.toBits
  simpa [lrintWith] using this

theorem llrint_permitted (rm : RoundingMode) (a : T) :
    LrintPermitted (f := Format.binary128) rm 64 a.toBits (llrintWith rm a).1.toBitVec
      (llrintWith rm a).2 :=
  lrint_permitted rm a

end LongDouble

end C
end AArch64Float
