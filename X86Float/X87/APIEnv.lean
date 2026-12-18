/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Csimp
public import X86Float.X87.Exec.Basic
public import X86Float.X87.Fast.Exec

open IEEEFloat

@[expose] public section

/-!
# Public API: the x87 instructions under the control and status words

`Ext.addEnv env x y : Option (Step Ext)` and the other `…Env` forms on
`X86Float.X87.Ext` run the instruction in the environment `env` (`X87.Env`:
the control word and the status word) under every control word
(`X86Float/X87/Exec/Basic.lean`): rounding control, precision control, the
exception masks, unmasked exceptions with their bias-adjusted register
results, `ES` and `B`.  The `Step` gives the value written (`none` when an
unmasked exception suppresses the write), the new status word and whether
a popping form pops; `Env.after` applies it to `env`.

A form returns `none` exactly when the instruction does not run in `env`
(`Env.ready?`), for one of two reasons:

* **a pending exception**: `ES` is set, or a sticky flag is set whose mask
  is clear, so the waiting instruction delivers the fault before it runs;
* **reserved precision control**: `PC = 01`, which the SDM calls reserved.

The forms of the operations that do not round (`ofF32Env`, `negEnv`,
`cvt32Env`, `fcomEnv`, …) are written with the value API
(`X86Float/X87/API.lean`) and compiled through its hooks.  The arithmetic,
the square root and the stores to binary32 and binary64 are the
specification (`X87.execArithReg` and the others) on `toBits`, with
`@[csimp]` hooks to `X86Float/X87/Fast/Exec.lean`.  The library's `fma`,
which is not an instruction, has no environment form.
-/

namespace X86Float
namespace X87
namespace Ext

section
variable (env : Env)


/-- `fld m32fp`: an unmasked denormal operand still loads. -/
def ofF32Env (a : F32) : Option (Step Ext) := execSimple env (ofF32With a) true
/-- `fld m64fp`. -/
def ofF64Env (a : F64) : Option (Step Ext) := execSimple env (ofF64With a) true
/-- `fild m16int`: exact, raises nothing. -/
def ofInt16Env (n : Int16) : Option (Step Ext) := execSimple env (ofInt16 n, {}) false
/-- `fild m32int`. -/
def ofInt32Env (n : Int32) : Option (Step Ext) := execSimple env (ofInt32 n, {}) false
/-- `fild m64int`. -/
def ofInt64Env (n : Int64) : Option (Step Ext) := execSimple env (ofInt64 n, {}) false
/-- `fchs`. -/
def negEnv (x : Ext) : Option (Step Ext) := execSimple env (x.neg, {}) false
/-- `fabs`. -/
def absEnv (x : Ext) : Option (Step Ext) := execSimple env (x.abs, {}) false
/-- `fld m80fp` and `fstp m80fp`: the 80 bits copied unchanged, nothing
raised, `C1` cleared. -/
def moveEnv (x : Ext) : Option (Step Ext) := execSimple env (x, {}) false

/-- `fist m16int`, rounding in `RC`. -/
def cvt16Env (x : Ext) : Option (Step Int16) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvt16With env.mode x) false false none
/-- `fist m32int`. -/
def cvt32Env (x : Ext) : Option (Step Int32) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvt32With env.mode x) false false none
/-- `fistp m64int`. -/
def cvt64Env (x : Ext) : Option (Step Int64) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvt64With env.mode x) false false none
/-- `fisttp m16int`. -/
def cvtt16Env (x : Ext) : Option (Step Int16) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvtt16With x) false false none
/-- `fisttp m32int`. -/
def cvtt32Env (x : Ext) : Option (Step Int32) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvtt32With x) false false none
/-- `fisttp m64int`. -/
def cvtt64Env (x : Ext) : Option (Step Int64) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (cvtt64With x) false false none

/-- `fst m32fp`, rounding in `RC` (an unmasked underflow by the tininess
of the operand at binary32). -/
def toF32Env (x : Ext) : Option (Step F32) := (X87.execFst32 env x.toBits).map (Step.map F32.ofBits)
/-- `fst m64fp`. -/
def toF64Env (x : Ext) : Option (Step F64) := (X87.execFst64 env x.toBits).map (Step.map F64.ofBits)

/-- A register form, under precision control and the exception masks. -/
def arithEnv (op : ArithOp) (x y : Ext) : Option (Step Ext) :=
  (X87.execArithReg env op x.toBits y.toBits).map (Step.map ofBits)
/-- `op m32fp`. -/
def arithF32Env (op : ArithOp) (x : Ext) (m : F32) : Option (Step Ext) :=
  (X87.execArithM32 env op x.toBits m.toBits).map (Step.map ofBits)
/-- `op m64fp`. -/
def arithF64Env (op : ArithOp) (x : Ext) (m : F64) : Option (Step Ext) :=
  (X87.execArithM64 env op x.toBits m.toBits).map (Step.map ofBits)
/-- `fiop m16int`. -/
def arithInt16Env (op : ArithOp) (x : Ext) (n : Int16) : Option (Step Ext) :=
  (X87.execArithInt env op 16 x.toBits n.toBitVec).map (Step.map ofBits)
/-- `fiop m32int`. -/
def arithInt32Env (op : ArithOp) (x : Ext) (n : Int32) : Option (Step Ext) :=
  (X87.execArithInt env op 32 x.toBits n.toBitVec).map (Step.map ofBits)
/-- `fsqrt`, under precision control (a square root never overflows or
underflows). -/
def sqrtEnv (x : Ext) : Option (Step Ext) := (X87.execFsqrt env x.toBits).map (Step.map ofBits)

/-- `fxam`: the class in `C3 C2 C0` and the sign in `C1`; raises nothing. -/
def fxamEnv (x : Ext) : Option (Step FxamClass) := (env.ready?).map fun _ => fxamStep env x.fxam
/-- `fcom ST(i)`. -/
def fcomEnv (x y : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fcom x y)
/-- `fcom m32fp`. -/
def fcomF32Env (x : Ext) (m : F32) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fcomF32 x m)
/-- `fcom m64fp`. -/
def fcomF64Env (x : Ext) (m : F64) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fcomF64 x m)
/-- `fucom ST(i)`. -/
def fucomEnv (x y : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fucom x y)
/-- `ftst`. -/
def ftstEnv (x : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env true (ftst x)
/-- `fcomi ST(i)`: the `ZF PF CF` update. -/
def fcomiEnv (x y : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env false (fcomi x y)
/-- `fucomi ST(i)`. -/
def fucomiEnv (x y : Ext) : Option (Step (Bool × Bool × Bool)) := execCmp env false (fucomi x y)

end

end Ext

/-! ## Hooks of the `…Env` arithmetic and stores -/

namespace Fast
namespace Ext

def arithInt16Env (env : Env) (op : ArithOp) (x : X87.Ext) (n : Int16) : Option (Step X87.Ext) :=
  Fast.execArithInt env op 16 x n.toBitVec
def arithInt32Env (env : Env) (op : ArithOp) (x : X87.Ext) (n : Int32) : Option (Step X87.Ext) :=
  Fast.execArithInt env op 32 x n.toBitVec
def sqrtEnv (env : Env) (x : X87.Ext) : Option (Step X87.Ext) :=
  (env.ready?).map fun pc => resolve env.cw env.sw (Fast.fsqrtPC pc env.mode x) false false none

end Ext
end Fast

namespace Ext

@[csimp] theorem toF32Env_eq_fast : @toF32Env = @Fast.execFst32 := by
  funext env x; rw [Fast.execFst32_eq_spec]; rfl
@[csimp] theorem toF64Env_eq_fast : @toF64Env = @Fast.execFst64 := by
  funext env x; rw [Fast.execFst64_eq_spec]; rfl
@[csimp] theorem arithEnv_eq_fast : @arithEnv = @Fast.execArithReg := by
  funext env op x y; rw [Fast.execArithReg_eq_spec]; rfl
@[csimp] theorem arithF32Env_eq_fast : @arithF32Env = @Fast.execArithM32 := by
  funext env op x m; rw [Fast.execArithM32_eq_spec]; rfl
@[csimp] theorem arithF64Env_eq_fast : @arithF64Env = @Fast.execArithM64 := by
  funext env op x m; rw [Fast.execArithM64_eq_spec]; rfl
@[csimp] theorem arithInt16Env_eq_fast : @arithInt16Env = @Fast.Ext.arithInt16Env := by
  funext env op x n; rw [Fast.Ext.arithInt16Env, Fast.execArithInt_eq_spec]; rfl
@[csimp] theorem arithInt32Env_eq_fast : @arithInt32Env = @Fast.Ext.arithInt32Env := by
  funext env op x n; rw [Fast.Ext.arithInt32Env, Fast.execArithInt_eq_spec]; rfl
@[csimp] theorem sqrtEnv_eq_fast : @sqrtEnv = @Fast.Ext.sqrtEnv := by
  funext env x
  unfold sqrtEnv Fast.Ext.sqrtEnv X87.execFsqrt
  rw [Option.map_map]
  congr 1; funext pc
  rw [Fast.fsqrtPC_eq_spec, Function.comp_apply, ← Fast.resolve_map_none]
  rfl

/-! ## The register forms by operation

Defined after the hooks, so that they compile through `arithEnv`'s. -/

section
variable (env : Env)

/-- `fadd`. -/
def addEnv (x y : Ext) : Option (Step Ext) := arithEnv env .add x y
/-- `fsub`. -/
def subEnv (x y : Ext) : Option (Step Ext) := arithEnv env .sub x y
/-- `fmul`. -/
def mulEnv (x y : Ext) : Option (Step Ext) := arithEnv env .mul x y
/-- `fdiv`. -/
def divEnv (x y : Ext) : Option (Step Ext) := arithEnv env .div x y

end

end Ext
end X87
end X86Float
