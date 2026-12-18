/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

open IEEEFloat

/-!
# Negative cases for the audit's integer-only boundary

`HardwareFloatTest.NativeCheck fixture` runs `nativeBoundaryProblems` on this
module and requires exactly these reports: `F64.addWith`, an excluded name
whose compiled code calls the rewritten `F64.add` and so reaches
`Native.F64.add`; and `F64.mulWith`, whose own code is the integer
implementation but whose active `@[csimp]` substitution (`mulHost`) reaches
`Native.F64.mul`; `F64.macroWith`, a `@[macro_inline]` definition with no
compiled code of its own, whose body (expanded in `useMacro`) calls the
rewritten `F64.add`; and `F32.toBF16`, a conversion to a half format whose
code calls the rewritten `F32.mul`.  `F64.subWith` (the integer
implementation) and `addOk` (not an excluded name) must not be reported.

`csimpProblems` on this module must report `slowVia_eq_viaApi`, an
unapproved substitution whose replacement `viaApi` passes the kernel walk
(it calls `F64.add`, defined over the specification) but whose compiled code
calls `Native.F64.add`, and `mulWith_eq_mulHost` for the same reason.  The
order check must report `late`, which tests its operands after the host
operation.  Test code only.
-/

namespace HardwareFloatTest.NativeBoundary

def F64.addWith (a b : IEEEFloat.F64) : IEEEFloat.F64 := X86Float.F64.add a b

def F64.subWith (a b : IEEEFloat.F64) : IEEEFloat.F64 := (X86Float.F64.subWith .nearestEven a b).1

def addOk (a b : IEEEFloat.F64) : IEEEFloat.F64 := X86Float.F64.add a b

def F64.mulWith (a b : IEEEFloat.F64) : IEEEFloat.F64 := (X86Float.F64.mulWith .nearestEven a b).1

def mulHost (a b : IEEEFloat.F64) : IEEEFloat.F64 := X86Float.F64.mul a b

@[csimp] theorem mulWith_eq_mulHost : @F64.mulWith = @mulHost := rfl

@[macro_inline] def F64.macroWith (a b : IEEEFloat.F64) : IEEEFloat.F64 := X86Float.F64.add a b

def useMacro (a b : IEEEFloat.F64) : IEEEFloat.F64 := F64.macroWith a b

def F32.toBF16 (a : IEEEFloat.F32) : IEEEFloat.F32 := X86Float.F32.mul a a

def viaApi (a b : IEEEFloat.F64) : IEEEFloat.F64 := X86Float.F64.add a b

def slowVia (a b : IEEEFloat.F64) : IEEEFloat.F64 := (X86Float.F64.addWith .nearestEven a b).1

@[csimp] theorem slowVia_eq_viaApi : @slowVia = @viaApi := rfl

/-- An entry point that tests its operands after the host operation. -/
@[noinline] def late (a b : IEEEFloat.F64) : IEEEFloat.F64 :=
  let r := (Float.ofBits a.bits + Float.ofBits b.bits).toBits
  if IEEEFloat.Fast.nan64 a.bits || IEEEFloat.Fast.nan64 b.bits ||
    IEEEFloat.Fast.nan64 r then X86Float.Fast.F64.add a b else ⟨r⟩

end HardwareFloatTest.NativeBoundary
