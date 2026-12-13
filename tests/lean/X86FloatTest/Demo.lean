/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float
public import AArch64Float
meta import X86Float
meta import AArch64Float

/-!
# Demo walkthrough (docs/DEMO.md)

The Lean half of `docs/DEMO.md`: the same computation on x86-64 and
AArch64 side by side, a theorem proved on the spot, the headline theorems,
literals and printing, and the axiom audit.  Run it with
`lake env lean tests/lean/X86FloatTest/Demo.lean`, or open it in the editor.
Every `#guard` is checked by `lake test` (which imports this module).
-/

namespace X86FloatTest.Demo

/-! ## Step 2: one computation, two architectures -/

-- 0.0 / 0.0: the default NaN is negative on x86, positive on A64
#eval X86Float.F64.div 0#64 0#64
#eval AArch64Float.F64.div 0#64 0#64
#guard X86Float.F64.div 0#64 0#64 == 0xFFF8000000000000#64
#guard AArch64Float.F64.div 0#64 0#64 == 0x7FF8000000000000#64
#guard X86Float.F64.divWith .nearestEven 0#64 0#64 == (0xFFF8000000000000#64, { invalid := true })
#guard AArch64Float.F64.divWith AArch64Float.Env.default 0#64 0#64 ==
  (0x7FF8000000000000#64, { invalid := true })

-- (int)NaN under Annex F: x86 cvttsd2si gives INT_MIN, A64 fcvtzs saturates to 0
#eval X86Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64
#eval AArch64Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64
#guard X86Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64 == (0x80000000#32, { invalid := true })
#guard AArch64Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64 == (0#32, { invalid := true })

-- fma(0, inf, qNaN): x86 returns the qNaN without invalid; A64 raises invalid
-- and returns its default NaN (x86 `fma x y z` = x*y+z; A64 `madd n m a` = a + n*m)
#eval X86Float.F64.fmaWith .nearestEven 0#64 0x7FF0000000000000#64 0x7FF8000000000001#64
#eval AArch64Float.F64.maddWith AArch64Float.Env.default
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64
#guard X86Float.F64.fmaWith .nearestEven 0#64 0x7FF0000000000000#64 0x7FF8000000000001#64 ==
  (0x7FF8000000000001#64, {})
#guard AArch64Float.F64.maddWith AArch64Float.Env.default
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64 == (0x7FF8000000000000#64, { invalid := true })

-- tininess: 2^-126 - 2^-152 (a double) to single rounds up to the minimum normal 2^-126.
-- x86 detects tininess after rounding (not tiny: precision only);
-- A64 detects it before rounding (tiny: underflow and inexact)
#eval X86Float.F64.toF32With .nearestEven 0x380FFFFFF8000000#64
#eval AArch64Float.F64.toF32With AArch64Float.Env.default 0x380FFFFFF8000000#64
#guard X86Float.F64.toF32With .nearestEven 0x380FFFFFF8000000#64 ==
  (0x00800000#32, { precision := true })
#guard AArch64Float.F64.toF32With AArch64Float.Env.default 0x380FFFFFF8000000#64 ==
  (0x00800000#32, { underflow := true, precision := true })

/-! ## Step 3: a theorem on the spot, and the headline theorems -/

-- the spec computes in the kernel: 0.1 + 0.2 = 0.30000000000000004, on both architectures
example : X86Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 = 0x3FD3333333333334#64 := by
  decide +kernel
example : AArch64Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 =
    X86Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 := by
  decide +kernel

-- a short proof from a headline theorem: C's `a + b` on either architecture is a
-- result the C11 Annex F contract permits, for all inputs
example (a b : BitVec 64) : X86Float.C.Double.BinPermitted .add a b (X86Float.F64.add a b) :=
  (X86Float.C.Double.x86_permitted a b a).1
example (a b : BitVec 64) :
    AArch64Float.C.Double.BinPermitted .add a b (AArch64Float.C.Double.add a b) :=
  (AArch64Float.C.Double.a64_permitted a b a).1

-- the reference implementation (integer arithmetic) is the specification
#check @X86Float.Ref.add_eq_spec
#check @AArch64Float.Ref.fadd_fn
-- the compiled API runs other code, by proved @[csimp] lemmas
#check @X86Float.F64.add_eq_fast
#check @AArch64Float.F64.add_eq_ref
-- the NaN rules do not matter for non-NaN operands and a non-NaN result
#check @IEEEFloat.Spec.add_indep
-- consumer facts: cvttsd2si and fcvtzs agree with C's (int) where it is defined
#check @X86Float.F64.cvtt32_of_toInt32?
#check @AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?

-- more headline theorems (statements too long to print in a demo; these
-- lines only check that the names exist)
example := @X86Float.add_x86_indep
example := @AArch64Float.fadd_indep
example := @X86Float.C.Double.x86_permitted
example := @AArch64Float.C.Double.a64_permitted
example := @X86Float.C.Double.annexF_permitted
example := @AArch64Float.C.Double.annexF_permitted
example := @AArch64Float.Consumer.Double.zero_div_zero

/-! ## Step 4: literals and printing -/

#eval X86Float.F64.ofCLiteral? "0.1"
#eval X86Float.F64.ofCLiteral? "0x1.999999999999ap-4"
#eval X86Float.F32.ofCLiteral? "0.1f"
#eval X86Float.F64.ofCLiteral? "1e400"
#eval X86Float.Literal.toShortestDecimal X86Float.Format.binary64 0x3FD3333333333334#64
#eval X86Float.Literal.toHexString X86Float.Format.binary64 0x3FD3333333333334#64
#guard (X86Float.F64.ofCLiteral? "0.1").toOption == some (0x3FB999999999999A#64, { precision := true })
#guard (X86Float.F64.ofCLiteral? "0x1.999999999999ap-4").toOption == some (0x3FB999999999999A#64, {})
#guard (X86Float.F32.ofCLiteral? "0.1f").toOption == some (0x3DCCCCCD#32, { precision := true })
#guard (X86Float.F64.ofCLiteral? "1e400").toOption ==
  some (0x7FF0000000000000#64, { overflow := true, precision := true })
#guard X86Float.Literal.toShortestDecimal X86Float.Format.binary64 0x3FD3333333333334#64 ==
  "3.0000000000000004e-1"
#guard X86Float.Literal.toHexString X86Float.Format.binary64 0x3FD3333333333334#64 ==
  "0x1.3333333333334p-2"

/-! ## Step 7: the axiom audit -/

#print axioms X86Float.Ref.add_eq_spec
#print axioms AArch64Float.Ref.fadd_fn
#print axioms X86Float.F64.add_eq_fast
#print axioms AArch64Float.F64.add_eq_ref
#print axioms X86Float.C.Double.x86_permitted
#print axioms AArch64Float.C.Double.a64_permitted
#print axioms AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?

end X86FloatTest.Demo
