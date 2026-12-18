/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.FastConv
public import X86Float.X87.FastOfInt
public import X86Float.X87.FastStore
public import X86Float.X87.FastInt

open IEEEFloat

@[expose] public section

/-!
# `@[csimp]` hooks: the x87 API runs the fast implementations

Each theorem states that a public `X86Float.X87` function (defined by the
specification, `X86Float/X87/Spec/Basic.lean`) equals its `X86Float.X87.Fast`
counterpart, through the reference (`X86Float.X87.Ref`); the compiler then
uses the fast version wherever these hooks are visible (`import X86Float`).
The generic forms `fldFrom`, `fstTo`, `toInt?` and `toIntRound?` stay on
the specification's definitions;
`ofInt128With` and `ofUInt128With` run the fast `ofInt`, which takes the reference
for magnitudes of `2^64` and above.
-/

namespace X86Float
namespace X87

@[csimp] theorem fld32_eq_fast : @fld32 = @Fast.fld32 := by
  funext a; rw [Fast.fld32_eq, Ref.fld32_eq]
@[csimp] theorem fld64_eq_fast : @fld64 = @Fast.fld64 := by
  funext a; rw [Fast.fld64_eq, Ref.fld64_eq]
@[csimp] theorem fst32_eq_fast : @fst32 = @Fast.fst32 := by
  funext rm x; rw [Fast.fst32_eq, Ref.fst32_eq]
@[csimp] theorem fst64_eq_fast : @fst64 = @Fast.fst64 := by
  funext rm x; rw [Fast.fst64_eq, Ref.fst64_eq]

@[csimp] theorem ofInt_eq_fast : @ofInt = @Fast.ofInt := by
  funext rm n; rw [Fast.ofInt_eq, Ref.ofInt_eq]
@[csimp] theorem fild_eq_fast : @fild = @Fast.fild := by
  funext w n; rw [Fast.fild_eq, Ref.fild_eq]
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.ofInt64 := by
  funext n; rw [Fast.ofInt64_eq, Ref.ofInt64_eq]
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.ofUInt64 := by
  funext n; rw [Fast.ofUInt64_eq, Ref.ofUInt64_eq]
@[csimp] theorem ofInt128With_eq_fast : @ofInt128With = @Fast.ofInt128With := by
  funext rm n; rw [Fast.ofInt128With_eq, Ref.ofInt128With_eq]
@[csimp] theorem ofUInt128With_eq_fast : @ofUInt128With = @Fast.ofUInt128With := by
  funext rm n; rw [Fast.ofUInt128With_eq, Ref.ofUInt128With_eq]

@[csimp] theorem fist_eq_fast : @fist = @Fast.fist := by
  funext rm w x; rw [Fast.fist_eq, Ref.fist_eq]
@[csimp] theorem fisttp_eq_fast : @fisttp = @Fast.fisttp := by
  funext w x; rw [Fast.fisttp_eq, Ref.fisttp_eq]
@[csimp] theorem toInt128?_eq_fast : @toInt128? = @Fast.toInt128? := by
  funext x; rw [Fast.toInt128?_eq, Ref.toInt128?_eq]
@[csimp] theorem toUInt128?_eq_fast : @toUInt128? = @Fast.toUInt128? := by
  funext x; rw [Fast.toUInt128?_eq, Ref.toUInt128?_eq]
@[csimp] theorem toInt16?_eq_fast : @toInt16? = @Fast.toInt16? := by
  funext x; rw [Fast.toInt16?_eq, Ref.toInt16?_eq]
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.toInt32? := by
  funext x; rw [Fast.toInt32?_eq, Ref.toInt32?_eq]
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.toInt64? := by
  funext x; rw [Fast.toInt64?_eq, Ref.toInt64?_eq]
@[csimp] theorem toUInt16?_eq_fast : @toUInt16? = @Fast.toUInt16? := by
  funext x; rw [Fast.toUInt16?_eq, Ref.toUInt16?_eq]
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.toUInt32? := by
  funext x; rw [Fast.toUInt32?_eq, Ref.toUInt32?_eq]
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.toUInt64? := by
  funext x; rw [Fast.toUInt64?_eq, Ref.toUInt64?_eq]

@[csimp] theorem cls_eq_fast : @cls = @Fast.cls := by
  funext x; rw [Fast.cls_eq, Ref.cls_eq]
@[csimp] theorem fxamClass_eq_fast : @fxamClass = @Fast.fxamClass := by
  funext x; rw [Fast.fxamClass_eq, Ref.fxamClass_eq]
@[csimp] theorem fxam_eq_fast : @fxam = @Fast.fxam := by
  funext x; rw [Fast.fxam_eq, Ref.fxam_eq]
@[csimp] theorem fchs_eq_fast : @fchs = @Fast.fchs := by
  funext x; rw [Fast.fchs_eq, Ref.fchs_eq]
@[csimp] theorem fabs_eq_fast : @fabs = @Fast.fabs := by
  funext x; rw [Fast.fabs_eq, Ref.fabs_eq]

end X87
end X86Float
