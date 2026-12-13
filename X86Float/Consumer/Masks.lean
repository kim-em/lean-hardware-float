/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Consumer.Basic

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# `fabs` and `fneg` by constant masks

```
        andpd  xmm0, [0x7FFFFFFFFFFFFFFF]    ; fabs (double)
        xorpd  xmm0, [0x8000000000000000]    ; -x   (double)
        andps  xmm0, [0x7FFFFFFF]            ; fabsf
        xorps  xmm0, [0x80000000]            ; -x   (float)
```

Each is equal, on the low-lane bits, to `F64.abs`/`F64.neg`/`F32.abs`/`F32.neg` (and so to
the C view's `fabs` and unary minus): every bit pattern, NaN payloads and signalling NaNs
included, with no quieting.  These instructions raise no flags.  (The packed forms also act on
the upper lane of the register; that is the instruction semantics' business, docs/SPEC.md §7.)
-/

namespace X86Float
namespace Consumer

/-- `andpd xmm0, [0x7FFF…F]`. -/
def fabsF64 (x : BitVec 64) : BitVec 64 := andpd x 0x7FFFFFFFFFFFFFFF#64
/-- `xorpd xmm0, [0x8000…0]`. -/
def fnegF64 (x : BitVec 64) : BitVec 64 := xorpd x 0x8000000000000000#64
/-- `andps xmm0, [0x7FFFFFFF]`. -/
def fabsF32 (x : BitVec 32) : BitVec 32 := andps x 0x7FFFFFFF#32
/-- `xorps xmm0, [0x80000000]`. -/
def fnegF32 (x : BitVec 32) : BitVec 32 := xorps x 0x80000000#32

theorem fabsF64_eq (x : BitVec 64) : fabsF64 x = F64.abs x := by
  have hm : (~~~(Bits.signMask Format.binary64) : BitVec 64) = 0x7FFFFFFFFFFFFFFF#64 := by decide
  exact congrArg (x &&& ·) hm.symm

theorem fnegF64_eq (x : BitVec 64) : fnegF64 x = F64.neg x := by
  have hm : (show BitVec 64 from Bits.signMask Format.binary64) = 0x8000000000000000#64 := by decide
  exact congrArg (x ^^^ ·) hm.symm

theorem fabsF32_eq (x : BitVec 32) : fabsF32 x = F32.abs x := by
  have hm : (~~~(Bits.signMask Format.binary32) : BitVec 32) = 0x7FFFFFFF#32 := by decide
  exact congrArg (x &&& ·) hm.symm

theorem fnegF32_eq (x : BitVec 32) : fnegF32 x = F32.neg x := by
  have hm : (show BitVec 32 from Bits.signMask Format.binary32) = 0x80000000#32 := by decide
  exact congrArg (x ^^^ ·) hm.symm

theorem fabsF64_eq_C (x : BitVec 64) : fabsF64 x = C.Double.fabs x := fabsF64_eq x
theorem fnegF64_eq_C (x : BitVec 64) : fnegF64 x = C.Double.neg x := fnegF64_eq x
theorem fabsF32_eq_C (x : BitVec 32) : fabsF32 x = C.Single.fabs x := fabsF32_eq x
theorem fnegF32_eq_C (x : BitVec 32) : fnegF32 x = C.Single.neg x := fnegF32_eq x

end Consumer
end X86Float
