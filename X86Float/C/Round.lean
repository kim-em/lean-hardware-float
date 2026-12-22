/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.Basic
public import X86Float.RoundInt
public import X86Float.Theory.Policy
public import X86Float.Theory.QuietNaN
public import IEEEFloat.C.Round

open IEEEFloat

@[expose] public section

/-!
# Rounding to integers in the C view: `double` and `float`

`rint`, `nearbyint`, `trunc`, `floor`, `ceil`, `round`, `roundeven`,
`lrint` and `llrint` (C11 7.12.9, F.10.6) on x86-64, as `roundsd`/`roundss`
(SSE4.1, Intel SDM Vol. 2B) and `cvtsd2si`/`cvtss2si` compute them.  The
immediate's bits 1:0 select the direction, bit 2 takes `MXCSR.RC` instead,
and bit 3 suppresses the precision exception:

| function    | immediate | direction        |
|-------------|-----------|------------------|
| `rint`      | 4         | `MXCSR.RC`       |
| `nearbyint` | 12        | `MXCSR.RC`, no PE |
| `floor`     | 9         | down             |
| `ceil`      | 10        | up               |
| `trunc`     | 11        | toward zero      |
| `roundeven` | 8         | to nearest even  |

`round` (ties away from zero) has no immediate: it is the generic
`Spec.roundIntegral x86Policy` in `.nearestAway`, without inexact.
`lrint` and `llrint` (`long` and `long long` are 64-bit) are
`cvtsd2si`/`cvtss2si` to a 64-bit register in `MXCSR.RC`.

Each function has a form `fWith rm a` returning the result and the flags
under the rounding direction `rm`, and `f a` in round to nearest.  The
theorems `…_permitted` say that each result and its flags are permitted
(`IEEEFloat/C/Round.lean`).
-/

namespace X86Float
namespace C

open IEEEFloat.C (RoundFn RoundPermitted LrintPermitted QuietsQNaN)

variable {f : Format}

theorem quietsQNaN (hf : f.WF) : QuietsQNaN x86Policy f := by
  intro a hn hs
  refine ⟨NaN.quiet a, ?_, ?_⟩
  · show NaN.propagate [a] = _
    simp [NaN.propagate, List.find?, hn, hs]
  · exact Bits.isQNaN_of_isSNaN (Bits.isNaN_quiet hf hn) (Bits.isSNaN_quiet hf hn)

theorem round_permitted (hf : f.WF) (hpe : f.fracBits ≤ f.bias) (fn : RoundFn) (rm : RoundingMode)
    (imm : UInt8) (hm : SSE.roundMode imm rm = fn.mode rm) (he : SSE.roundExact imm = fn.exact)
    (a : Bits f) :
    RoundPermitted fn rm a (SSE.round f rm imm a).1 (SSE.round f rm imm a).2 := by
  unfold SSE.round
  rw [hm, he]
  exact IEEEFloat.C.roundIntegral_permitted x86Policy hf hpe rfl x86Policy_nan_lawful (quietsQNaN hf)
    fn rm a

theorem cvt_permitted (rm : RoundingMode) (a : Bits f) :
    LrintPermitted rm 64 a (Spec.toInt x86Policy f rm true 64 a).1
      (Spec.toInt x86Policy f rm true 64 a).2 :=
  IEEEFloat.C.toInt_rm_permitted x86Policy rfl 64 (fun _ => ⟨rfl, rfl, rfl⟩) rm a

namespace Double

/-- `rint`: `roundsd` with immediate 4. -/
def rintWith (rm : RoundingMode) (a : T) : T × Flags := F64.roundsdWith rm 4 a
@[inherit_doc rintWith] def rint (a : T) : T := (rintWith .nearestEven a).1
/-- `nearbyint`: `roundsd` with immediate 12. -/
def nearbyintWith (rm : RoundingMode) (a : T) : T × Flags := F64.roundsdWith rm 12 a
@[inherit_doc nearbyintWith] def nearbyint (a : T) : T := (nearbyintWith .nearestEven a).1
/-- `floor`: `roundsd` with immediate 9. -/
def floorWith (rm : RoundingMode) (a : T) : T × Flags := F64.roundsdWith rm 9 a
@[inherit_doc floorWith] def floor (a : T) : T := (floorWith .nearestEven a).1
/-- `ceil`: `roundsd` with immediate 10. -/
def ceilWith (rm : RoundingMode) (a : T) : T × Flags := F64.roundsdWith rm 10 a
@[inherit_doc ceilWith] def ceil (a : T) : T := (ceilWith .nearestEven a).1
/-- `trunc`: `roundsd` with immediate 11. -/
def truncWith (rm : RoundingMode) (a : T) : T × Flags := F64.roundsdWith rm 11 a
@[inherit_doc truncWith] def trunc (a : T) : T := (truncWith .nearestEven a).1
/-- `roundeven`: `roundsd` with immediate 8. -/
def roundevenWith (rm : RoundingMode) (a : T) : T × Flags := F64.roundsdWith rm 8 a
@[inherit_doc roundevenWith] def roundeven (a : T) : T := (roundevenWith .nearestEven a).1
/-- `round`: to nearest, ties away from zero, without inexact (no
instruction). -/
def roundWith (_rm : RoundingMode) (a : T) : T × Flags :=
  F64.lift (Spec.roundIntegral x86Policy F64.fmt .nearestAway false a.toBits)
/-- `lrint`: `cvtsd2si` to a 64-bit register. -/
def lrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := F64.cvt64With rm a
@[inherit_doc lrintWith] def lrint (a : T) : Int64 := (lrintWith .nearestEven a).1
/-- `llrint`: as `lrint`. -/
def llrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := F64.cvt64With rm a
@[inherit_doc llrintWith] def llrint (a : T) : Int64 := (llrintWith .nearestEven a).1

/-- `roundWith` on the integer kernel. -/
def roundWithFast (_rm : RoundingMode) (a : T) : T × Flags :=
  F64.lift (IEEEFloat.Fast.roundIntegralN x86Policy F64.fmt .nearestAway false a.toBits)

@[csimp] theorem roundWith_eq_fast : @roundWith = @roundWithFast := by
  funext rm a
  exact congrArg F64.lift
    (IEEEFloat.Fast.roundIntegralN_eq x86Policy (f := Format.binary64) (by decide) (by decide) _ _ _).symm

-- after the hook, so that it compiles to the kernel
@[inherit_doc roundWith] def round (a : T) : T := (roundWith .nearestEven a).1
end Double

namespace Single

/-- `rint`: `roundss` with immediate 4. -/
def rintWith (rm : RoundingMode) (a : T) : T × Flags := F32.roundssWith rm 4 a
@[inherit_doc rintWith] def rint (a : T) : T := (rintWith .nearestEven a).1
/-- `nearbyint`: `roundss` with immediate 12. -/
def nearbyintWith (rm : RoundingMode) (a : T) : T × Flags := F32.roundssWith rm 12 a
@[inherit_doc nearbyintWith] def nearbyint (a : T) : T := (nearbyintWith .nearestEven a).1
/-- `floor`: `roundss` with immediate 9. -/
def floorWith (rm : RoundingMode) (a : T) : T × Flags := F32.roundssWith rm 9 a
@[inherit_doc floorWith] def floor (a : T) : T := (floorWith .nearestEven a).1
/-- `ceil`: `roundss` with immediate 10. -/
def ceilWith (rm : RoundingMode) (a : T) : T × Flags := F32.roundssWith rm 10 a
@[inherit_doc ceilWith] def ceil (a : T) : T := (ceilWith .nearestEven a).1
/-- `trunc`: `roundss` with immediate 11. -/
def truncWith (rm : RoundingMode) (a : T) : T × Flags := F32.roundssWith rm 11 a
@[inherit_doc truncWith] def trunc (a : T) : T := (truncWith .nearestEven a).1
/-- `roundeven`: `roundss` with immediate 8. -/
def roundevenWith (rm : RoundingMode) (a : T) : T × Flags := F32.roundssWith rm 8 a
@[inherit_doc roundevenWith] def roundeven (a : T) : T := (roundevenWith .nearestEven a).1
/-- `round`: to nearest, ties away from zero, without inexact (no
instruction). -/
def roundWith (_rm : RoundingMode) (a : T) : T × Flags :=
  F32.lift (Spec.roundIntegral x86Policy F32.fmt .nearestAway false a.toBits)
/-- `lrintf`: `cvtss2si` to a 64-bit register. -/
def lrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := F32.cvt64With rm a
@[inherit_doc lrintWith] def lrint (a : T) : Int64 := (lrintWith .nearestEven a).1
/-- `llrintf`: as `lrintf`. -/
def llrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := F32.cvt64With rm a
@[inherit_doc llrintWith] def llrint (a : T) : Int64 := (llrintWith .nearestEven a).1

/-- `roundWith` on the integer kernel. -/
def roundWithFast (_rm : RoundingMode) (a : T) : T × Flags :=
  F32.lift (IEEEFloat.Fast.roundIntegralN x86Policy F32.fmt .nearestAway false a.toBits)

@[csimp] theorem roundWith_eq_fast : @roundWith = @roundWithFast := by
  funext rm a
  exact congrArg F32.lift
    (IEEEFloat.Fast.roundIntegralN_eq x86Policy (f := Format.binary32) (by decide) (by decide) _ _ _).symm

-- after the hook, so that it compiles to the kernel
@[inherit_doc roundWith] def round (a : T) : T := (roundWith .nearestEven a).1
end Single

/-! ## The results are permitted -/

section
variable (rm : RoundingMode)

private theorem hf64 : Format.binary64.WF := by decide
private theorem hp64 : Format.binary64.fracBits ≤ Format.binary64.bias := by decide
private theorem hf32 : Format.binary32.WF := by decide
private theorem hp32 : Format.binary32.fracBits ≤ Format.binary32.bias := by decide

/-- The rounding functions on `double`, with the function each one is. -/
def Double.roundFns : List (RoundFn × (RoundingMode → Double.T → Double.T × Flags)) :=
  [(.rint, Double.rintWith), (.nearbyint, Double.nearbyintWith), (.floor, Double.floorWith),
   (.ceil, Double.ceilWith), (.trunc, Double.truncWith), (.roundeven, Double.roundevenWith),
   (.round, Double.roundWith)]

theorem Double.round_permitted (fn : RoundFn) (g : RoundingMode → Double.T → Double.T × Flags)
    (h : (fn, g) ∈ Double.roundFns) (a : Double.T) :
    RoundPermitted (f := Format.binary64) fn rm a.toBits (g rm a).1.toBits (g rm a).2 := by
  simp only [Double.roundFns, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  all_goals first
    | exact C.round_permitted hf64 hp64 _ rm _ (by cases rm <;> rfl) rfl a.toBits
    | exact IEEEFloat.C.roundIntegral_permitted x86Policy hf64 hp64 rfl x86Policy_nan_lawful
        (quietsQNaN hf64) .round rm a.toBits

theorem Double.lrint_permitted (a : Double.T) :
    LrintPermitted (f := Format.binary64) rm 64 a.toBits (Double.lrintWith rm a).1.toBitVec (Double.lrintWith rm a).2 := by
  have := cvt_permitted (f := Format.binary64) rm a.toBits
  simpa [Double.lrintWith, F64.cvt64With] using this

theorem Double.llrint_permitted (a : Double.T) :
    LrintPermitted (f := Format.binary64) rm 64 a.toBits (Double.llrintWith rm a).1.toBitVec (Double.llrintWith rm a).2 :=
  Double.lrint_permitted rm a

/-- The rounding functions on `float`, with the function each one is. -/
def Single.roundFns : List (RoundFn × (RoundingMode → Single.T → Single.T × Flags)) :=
  [(.rint, Single.rintWith), (.nearbyint, Single.nearbyintWith), (.floor, Single.floorWith),
   (.ceil, Single.ceilWith), (.trunc, Single.truncWith), (.roundeven, Single.roundevenWith),
   (.round, Single.roundWith)]

theorem Single.round_permitted (fn : RoundFn) (g : RoundingMode → Single.T → Single.T × Flags)
    (h : (fn, g) ∈ Single.roundFns) (a : Single.T) :
    RoundPermitted (f := Format.binary32) fn rm a.toBits (g rm a).1.toBits (g rm a).2 := by
  simp only [Single.roundFns, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  all_goals first
    | exact C.round_permitted hf32 hp32 _ rm _ (by cases rm <;> rfl) rfl a.toBits
    | exact IEEEFloat.C.roundIntegral_permitted x86Policy hf32 hp32 rfl x86Policy_nan_lawful
        (quietsQNaN hf32) .round rm a.toBits

theorem Single.lrint_permitted (a : Single.T) :
    LrintPermitted (f := Format.binary32) rm 64 a.toBits (Single.lrintWith rm a).1.toBitVec (Single.lrintWith rm a).2 := by
  have := cvt_permitted (f := Format.binary32) rm a.toBits
  simpa [Single.lrintWith, F32.cvt64With] using this

theorem Single.llrint_permitted (a : Single.T) :
    LrintPermitted (f := Format.binary32) rm 64 a.toBits (Single.llrintWith rm a).1.toBitVec (Single.llrintWith rm a).2 :=
  Single.lrint_permitted rm a

end

end C
end X86Float
