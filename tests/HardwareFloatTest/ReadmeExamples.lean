/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float

/-!
# The README's examples

Every `#eval` of `README.md`, as a `#guard` on the result its comment
states, so that the README's code stays current with the API.
-/

namespace HardwareFloatTest.ReadmeExamples

section X86
open IEEEFloat X86Float

#guard F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩ = F64.ofBits 0x3fd3333333333334#64
#guard toString (F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩) == "3.0000000000000004e-1"
#guard F64.addWith .up ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩ ==
  (F64.ofBits 0x3fd3333333333334#64, { precision := true })
#guard (F64.ofCLiteral? "0.1").toOption == some (F64.ofBits 0x3fb999999999999a#64, { precision := true })
#guard F64.cvtt32With ⟨0x7FF8000000000000⟩ == (-2147483648, { invalid := true })
#guard C.Double.fmin F64.defaultNaN ⟨0x3FF0000000000000⟩ = F64.ofBits 0x3ff0000000000000#64
#guard (F64.addWith .nearestEven ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩).1 =
  F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩
#guard F64.minWith ⟨0x3FF0000000000000⟩ ⟨0⟩ == (⟨0⟩, {})

-- The naming table's forms and the x87 and binary128 signatures.
example : Env → F64 → F64 → Outcome F64 := F64.addEnv
example : X87.Env → X87.Ext → X87.Ext → Option (X87.Step X87.Ext) := X87.Ext.addEnv
example : RoundingMode → X87.Ext → X87.Ext → X87.Ext × X87.Status := X87.Ext.addWith

end X86

section A64
open IEEEFloat AArch64Float

#guard F32.add ⟨0x7FC00002⟩ ⟨0x7F800001⟩ = F32.ofBits 0x7fc00001#32
#guard F32.minnmEnv { fz := true } ⟨0x7FC00000⟩ ⟨0x00000001⟩ == .ok ⟨0⟩ { denormal := true }
#guard F64.cvtnu32With ⟨0x41EFFFFFFFF00000⟩ == (4294967295, { invalid := true })
#guard F32.toF16Env { ahp := true } ⟨0x7F800000⟩ == .ok ⟨0x7fff⟩ { invalid := true }
#guard F128.addWith Env.default.mode (F128.ofF64 ⟨0x3FF0000000000000⟩) (F128.ofF64 ⟨0⟩) ==
  (F128.ofF64 ⟨0x3FF0000000000000⟩, {})

end A64

end HardwareFloatTest.ReadmeExamples
