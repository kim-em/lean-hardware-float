/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API

/-!
# Integer conversions compiled under the narrow import

Ordinary definitions in a `module` that imports only `AArch64Float.API`, as a
downstream user of the API alone might: they compile through the API's own
`@[csimp]` hooks (`AArch64Float/Fast/Csimp.lean`), not the native ones of the
library root.  Block `native` (`HardwareFloatTest.NativeTest`) runs them
against `IEEEFloat.Spec.ofInt`.  `@[noinline]` keeps each call compiled
here.
-/

public section

namespace HardwareFloatTest.IntConvNarrowA64

open IEEEFloat AArch64Float

@[noinline] def f64OfInt32 (n : Int32) : F64 := F64.ofInt32 n
@[noinline] def f64OfInt64 (n : Int64) : F64 := F64.ofInt64 n
@[noinline] def f64OfUInt32 (n : UInt32) : F64 := F64.ofUInt32 n
@[noinline] def f64OfUInt64 (n : UInt64) : F64 := F64.ofUInt64 n
@[noinline] def f64OfInt32With (n : Int32) : F64 × Flags := F64.ofInt32With n
@[noinline] def f64OfInt64With (rm : RoundingMode) (n : Int64) : F64 × Flags := F64.ofInt64With rm n
@[noinline] def f64OfUInt32With (n : UInt32) : F64 × Flags := F64.ofUInt32With n
@[noinline] def f64OfUInt64With (rm : RoundingMode) (n : UInt64) : F64 × Flags := F64.ofUInt64With rm n
@[noinline] def f32OfInt32 (n : Int32) : F32 := F32.ofInt32 n
@[noinline] def f32OfInt64 (n : Int64) : F32 := F32.ofInt64 n
@[noinline] def f32OfUInt32 (n : UInt32) : F32 := F32.ofUInt32 n
@[noinline] def f32OfUInt64 (n : UInt64) : F32 := F32.ofUInt64 n
@[noinline] def f32OfInt32With (rm : RoundingMode) (n : Int32) : F32 × Flags := F32.ofInt32With rm n
@[noinline] def f32OfInt64With (rm : RoundingMode) (n : Int64) : F32 × Flags := F32.ofInt64With rm n
@[noinline] def f32OfUInt32With (rm : RoundingMode) (n : UInt32) : F32 × Flags := F32.ofUInt32With rm n
@[noinline] def f32OfUInt64With (rm : RoundingMode) (n : UInt64) : F32 × Flags := F32.ofUInt64With rm n

end HardwareFloatTest.IntConvNarrowA64
