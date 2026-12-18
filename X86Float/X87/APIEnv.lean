/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Csimp
public import X86Float.X87.Exec
public import X86Float.X87.FastExec

open IEEEFloat

@[expose] public section

/-!
# Public API: the x87 instructions under the control and status words

Two forms of each instruction on `X86Float.X87.Ext`:

* `Ext.addEnv env x y : Option (Ext × Env)`: the operation in the
  environment `env` (`X87.Env`: the control word and the status word) when
  the control word is in scope (precision control extended, every
  exception masked; `Env.inScope`), with its flags and `C1` recorded in
  the status word; `none` otherwise;
* `Ext.arithExec env op x y : Option (Step Ext)`: the instruction under
  every control word (`X86Float/X87/Exec.lean`): precision control,
  unmasked exceptions and their bias-adjusted results; `none` when an
  unmasked exception is already pending.

The `…Env` forms and the `…Exec` forms of the operations that do not round
are written with the value API (`X86Float/X87/API.lean`) and compiled
through its hooks.  The `…Exec` forms of the arithmetic and the stores are
the specification (`X87.execArithReg` and the others) on `toBits`, with
`@[csimp]` hooks to `X86Float/X87/FastExec.lean`.
-/

namespace X86Float
namespace X87
namespace Ext

section
variable (env : Env)

/-! ## In scope -/

/-- `fld m32fp`. -/
def ofF32Env (a : F32) : Option (Ext × Env) := env.run fun _ => ofF32With a
/-- `fld m64fp`. -/
def ofF64Env (a : F64) : Option (Ext × Env) := env.run fun _ => ofF64With a
/-- `fst m32fp`, rounding in `RC`. -/
def toF32Env (x : Ext) : Option (F32 × Env) := env.run fun rm => toF32With rm x
/-- `fst m64fp`, rounding in `RC`. -/
def toF64Env (x : Ext) : Option (F64 × Env) := env.run fun rm => toF64With rm x
/-- `fild m16int`: exact, raises nothing. -/
def ofInt16Env (n : Int16) : Option (Ext × Env) := env.run fun _ => (ofInt16 n, {})
/-- `fild m32int`. -/
def ofInt32Env (n : Int32) : Option (Ext × Env) := env.run fun _ => (ofInt32 n, {})
/-- `fild m64int`. -/
def ofInt64Env (n : Int64) : Option (Ext × Env) := env.run fun _ => (ofInt64 n, {})
/-- `fist m16int`, rounding in `RC`. -/
def cvt16Env (x : Ext) : Option (Int16 × Env) := env.run fun rm => cvt16With rm x
/-- `fist m32int`. -/
def cvt32Env (x : Ext) : Option (Int32 × Env) := env.run fun rm => cvt32With rm x
/-- `fistp m64int`. -/
def cvt64Env (x : Ext) : Option (Int64 × Env) := env.run fun rm => cvt64With rm x
/-- `fisttp m16int`: truncation whatever `RC`. -/
def cvtt16Env (x : Ext) : Option (Int16 × Env) := env.run fun _ => cvtt16With x
/-- `fisttp m32int`. -/
def cvtt32Env (x : Ext) : Option (Int32 × Env) := env.run fun _ => cvtt32With x
/-- `fisttp m64int`. -/
def cvtt64Env (x : Ext) : Option (Int64 × Env) := env.run fun _ => cvtt64With x

/-- A register form, rounding in `RC`. -/
def arithEnv (op : ArithOp) (x y : Ext) : Option (Ext × Env) := env.run fun rm => arithWith op rm x y
/-- `op m32fp`. -/
def arithF32Env (op : ArithOp) (x : Ext) (m : F32) : Option (Ext × Env) :=
  env.run fun rm => arithF32With op rm x m
/-- `op m64fp`. -/
def arithF64Env (op : ArithOp) (x : Ext) (m : F64) : Option (Ext × Env) :=
  env.run fun rm => arithF64With op rm x m
/-- `fiop m16int`. -/
def arithInt16Env (op : ArithOp) (x : Ext) (n : Int16) : Option (Ext × Env) :=
  env.run fun rm => arithInt16With op rm x n
/-- `fiop m32int`. -/
def arithInt32Env (op : ArithOp) (x : Ext) (n : Int32) : Option (Ext × Env) :=
  env.run fun rm => arithInt32With op rm x n
/-- `fadd`. -/
def addEnv (x y : Ext) : Option (Ext × Env) := env.run fun rm => addWith rm x y
/-- `fsub`. -/
def subEnv (x y : Ext) : Option (Ext × Env) := env.run fun rm => subWith rm x y
/-- `fmul`. -/
def mulEnv (x y : Ext) : Option (Ext × Env) := env.run fun rm => mulWith rm x y
/-- `fdiv`. -/
def divEnv (x y : Ext) : Option (Ext × Env) := env.run fun rm => divWith rm x y
/-- `fsqrt`. -/
def sqrtEnv (x : Ext) : Option (Ext × Env) := env.run fun rm => sqrtWith rm x
/-- The library's `fma`, rounding in `RC`. -/
def fmaEnv (x y z : Ext) : Option (Ext × Env) := env.run fun rm => fmaWith rm x y z

/-- `fchs`, under every control word: no flags, `C1` cleared. -/
def negEnv (x : Ext) : Ext × Env := (x.neg, env.record {})
/-- `fabs`, under every control word: no flags, `C1` cleared. -/
def absEnv (x : Ext) : Ext × Env := (x.abs, env.record {})
/-- `fxam`, under every control word: the class in `C3 C2 C0`, the sign in
`C1`; no flags. -/
def fxamEnv (x : Ext) : Env := env.writeFxam x.fxam

/-- `fcom ST(i)`: writes `C3 C2 C0`. -/
def fcomEnv (x y : Ext) : Option Env := (env.runCmp true (fcom x y)).map Prod.snd
/-- `fcom m32fp`. -/
def fcomF32Env (x : Ext) (m : F32) : Option Env := (env.runCmp true (fcomF32 x m)).map Prod.snd
/-- `fcom m64fp`. -/
def fcomF64Env (x : Ext) (m : F64) : Option Env := (env.runCmp true (fcomF64 x m)).map Prod.snd
/-- `fucom ST(i)`. -/
def fucomEnv (x y : Ext) : Option Env := (env.runCmp true (fucom x y)).map Prod.snd
/-- `ftst`. -/
def ftstEnv (x : Ext) : Option Env := (env.runCmp true (ftst x)).map Prod.snd
/-- `fcomi ST(i)`: the `ZF PF CF` update; `C3 C2 C0` unchanged. -/
def fcomiEnv (x y : Ext) : Option (Option (Bool × Bool × Bool) × Env) := env.runCmp false (fcomi x y)
/-- `fucomi ST(i)`. -/
def fucomiEnv (x y : Ext) : Option (Option (Bool × Bool × Bool) × Env) :=
  env.runCmp false (fucomi x y)

/-! ## Under every control word -/

/-- `fld m32fp`: an unmasked denormal operand still loads. -/
def ofF32Exec (a : F32) : Option (Step Ext) := execSimple env (ofF32With a) true
/-- `fld m64fp`. -/
def ofF64Exec (a : F64) : Option (Step Ext) := execSimple env (ofF64With a) true
/-- `fild m16int`: exact, raises nothing. -/
def ofInt16Exec (n : Int16) : Option (Step Ext) := execSimple env (ofInt16 n, {}) false
/-- `fild m32int`. -/
def ofInt32Exec (n : Int32) : Option (Step Ext) := execSimple env (ofInt32 n, {}) false
/-- `fild m64int`. -/
def ofInt64Exec (n : Int64) : Option (Step Ext) := execSimple env (ofInt64 n, {}) false
/-- `fchs`. -/
def negExec (x : Ext) : Option (Step Ext) := execSimple env (x.neg, {}) false
/-- `fabs`. -/
def absExec (x : Ext) : Option (Step Ext) := execSimple env (x.abs, {}) false
/-- `fld m80fp` and `fstp m80fp`: the 80 bits copied unchanged, nothing
raised, `C1` cleared. -/
def moveExec (x : Ext) : Option (Step Ext) := execSimple env (x, {}) false

/-- `fist m16int`, rounding in `RC`. -/
def cvt16Exec (x : Ext) : Option (Step Int16) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvt16With env.mode x) false false none
/-- `fist m32int`. -/
def cvt32Exec (x : Ext) : Option (Step Int32) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvt32With env.mode x) false false none
/-- `fistp m64int`. -/
def cvt64Exec (x : Ext) : Option (Step Int64) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvt64With env.mode x) false false none
/-- `fisttp m16int`. -/
def cvtt16Exec (x : Ext) : Option (Step Int16) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvtt16With x) false false none
/-- `fisttp m32int`. -/
def cvtt32Exec (x : Ext) : Option (Step Int32) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvtt32With x) false false none
/-- `fisttp m64int`. -/
def cvtt64Exec (x : Ext) : Option (Step Int64) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvtt64With x) false false none

/-- `fst m32fp`, rounding in `RC` (an unmasked underflow by the tininess
of the operand at binary32). -/
def toF32Exec (x : Ext) : Option (Step F32) := (X87.execFst32 env x.toBits).map (Step.map F32.ofBits)
/-- `fst m64fp`. -/
def toF64Exec (x : Ext) : Option (Step F64) := (X87.execFst64 env x.toBits).map (Step.map F64.ofBits)

/-- A register form, under precision control and the exception masks. -/
def arithExec (op : ArithOp) (x y : Ext) : Option (Step Ext) :=
  (X87.execArithReg env op x.toBits y.toBits).map (Step.map ofBits)
/-- `op m32fp`. -/
def arithF32Exec (op : ArithOp) (x : Ext) (m : F32) : Option (Step Ext) :=
  (X87.execArithM32 env op x.toBits m.toBits).map (Step.map ofBits)
/-- `op m64fp`. -/
def arithF64Exec (op : ArithOp) (x : Ext) (m : F64) : Option (Step Ext) :=
  (X87.execArithM64 env op x.toBits m.toBits).map (Step.map ofBits)
/-- `fiop m16int`. -/
def arithInt16Exec (op : ArithOp) (x : Ext) (n : Int16) : Option (Step Ext) :=
  (X87.execArithInt env op 16 x.toBits n.toBitVec).map (Step.map ofBits)
/-- `fiop m32int`. -/
def arithInt32Exec (op : ArithOp) (x : Ext) (n : Int32) : Option (Step Ext) :=
  (X87.execArithInt env op 32 x.toBits n.toBitVec).map (Step.map ofBits)
/-- `fsqrt`, under precision control (a square root never overflows or
underflows). -/
def sqrtExec (x : Ext) : Option (Step Ext) := (X87.execFsqrt env x.toBits).map (Step.map ofBits)

/-- `fxam`: the class in `C3 C2 C0` and the sign in `C1`; raises nothing. -/
def fxamExec (x : Ext) : Option (Step FxamClass) := (env.ready?).map fun _ => fxamStep env x.fxam
/-- `fcom ST(i)`. -/
def fcomExec (x y : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fcom x y)
/-- `fcom m32fp`. -/
def fcomF32Exec (x : Ext) (m : F32) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fcomF32 x m)
/-- `fcom m64fp`. -/
def fcomF64Exec (x : Ext) (m : F64) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fcomF64 x m)
/-- `fucom ST(i)`. -/
def fucomExec (x y : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fucom x y)
/-- `ftst`. -/
def ftstExec (x : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env true (ftst x)
/-- `fcomi ST(i)`: the `ZF PF CF` update. -/
def fcomiExec (x y : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env false (fcomi x y)
/-- `fucomi ST(i)`. -/
def fucomiExec (x y : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env false (fucomi x y)

end

end Ext

/-! ## Hooks of the `…Exec` arithmetic and stores -/

namespace Fast
namespace Ext

def arithInt16Exec (env : Env) (op : ArithOp) (x : X87.Ext) (n : Int16) : Option (Step X87.Ext) :=
  Fast.execArithInt env op 16 x n.toBitVec
def arithInt32Exec (env : Env) (op : ArithOp) (x : X87.Ext) (n : Int32) : Option (Step X87.Ext) :=
  Fast.execArithInt env op 32 x n.toBitVec
def sqrtExec (env : Env) (x : X87.Ext) : Option (Step X87.Ext) :=
  (env.ready?).map fun pc => resolve env.cw env.sw (Fast.fsqrtPC pc env.mode x) false false none

end Ext
end Fast

namespace Ext

@[csimp] theorem toF32Exec_eq_fast : @toF32Exec = @Fast.execFst32 := by
  funext env x; rw [Fast.execFst32_eq_spec]; rfl
@[csimp] theorem toF64Exec_eq_fast : @toF64Exec = @Fast.execFst64 := by
  funext env x; rw [Fast.execFst64_eq_spec]; rfl
@[csimp] theorem arithExec_eq_fast : @arithExec = @Fast.execArithReg := by
  funext env op x y; rw [Fast.execArithReg_eq_spec]; rfl
@[csimp] theorem arithF32Exec_eq_fast : @arithF32Exec = @Fast.execArithM32 := by
  funext env op x m; rw [Fast.execArithM32_eq_spec]; rfl
@[csimp] theorem arithF64Exec_eq_fast : @arithF64Exec = @Fast.execArithM64 := by
  funext env op x m; rw [Fast.execArithM64_eq_spec]; rfl
@[csimp] theorem arithInt16Exec_eq_fast : @arithInt16Exec = @Fast.Ext.arithInt16Exec := by
  funext env op x n; rw [Fast.Ext.arithInt16Exec, Fast.execArithInt_eq_spec]; rfl
@[csimp] theorem arithInt32Exec_eq_fast : @arithInt32Exec = @Fast.Ext.arithInt32Exec := by
  funext env op x n; rw [Fast.Ext.arithInt32Exec, Fast.execArithInt_eq_spec]; rfl
@[csimp] theorem sqrtExec_eq_fast : @sqrtExec = @Fast.Ext.sqrtExec := by
  funext env x
  unfold sqrtExec Fast.Ext.sqrtExec X87.execFsqrt
  rw [Option.map_map]
  congr 1; funext pc
  rw [Fast.fsqrtPC_eq_spec, Function.comp_apply, ← Fast.resolve_map_none]
  rfl

end Ext
end X87
end X86Float
