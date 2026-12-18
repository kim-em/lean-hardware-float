/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Types
meta import IEEEFloat.Types

/-!
# `Repr` of the value types reads back with no namespace open

This file opens no namespace.  The `#guard`s check the printed strings on
compiled code (`Std.Format.pretty` does not reduce in the kernel), and each
printed string, pasted here as it is, elaborates to the value printed
(`decide +kernel`).  It is compiled as part of `lake -d tests build unittests`
(imported by `HardwareFloatTest.Main`).
-/

namespace HardwareFloatTest.ValueTypesRepr

#guard reprStr (IEEEFloat.F64.ofBits 0x3ff0000000000000#64) =
  "IEEEFloat.F64.ofBits 0x3ff0000000000000#64"
#guard reprStr (IEEEFloat.F32.ofBits 0x3f800000#32) = "IEEEFloat.F32.ofBits 0x3f800000#32"
#guard reprStr (IEEEFloat.F16.ofBits 0x0001#16) = "IEEEFloat.F16.ofBits 0x0001#16"
#guard reprStr (IEEEFloat.BF16.ofBits 0x3f80#16) = "IEEEFloat.BF16.ofBits 0x3f80#16"
#guard reprStr (default : IEEEFloat.F64) = "IEEEFloat.F64.ofBits 0x0000000000000000#64"
#guard reprStr (some (IEEEFloat.F64.ofBits 0xfff8000000000001#64)) =
  "some (IEEEFloat.F64.ofBits 0xfff8000000000001#64)"

-- the printed strings, pasted, are the values
example : IEEEFloat.F64.ofBits 0x3ff0000000000000#64 = ⟨0x3ff0000000000000⟩ := by decide +kernel
example : IEEEFloat.F32.ofBits 0x3f800000#32 = ⟨0x3f800000⟩ := by decide +kernel
example : IEEEFloat.F16.ofBits 0x0001#16 = ⟨1⟩ := by decide +kernel
example : IEEEFloat.BF16.ofBits 0x3f80#16 = ⟨0x3f80⟩ := by decide +kernel
example : IEEEFloat.F64.ofBits 0x0000000000000000#64 = default := by decide +kernel
example : some (IEEEFloat.F64.ofBits 0xfff8000000000001#64) = some ⟨0xfff8000000000001⟩ := by
  decide +kernel

end HardwareFloatTest.ValueTypesRepr
