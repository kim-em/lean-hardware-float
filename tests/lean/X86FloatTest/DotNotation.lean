/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# Dot notation on core types still finds the x86 methods

The types `Format`, `Flags`, `Spec.Cmp`, `Value` and `Bits` moved to the
`IEEEFloat` core; methods that stayed in the x86 layer are reached by dot
notation through the generated method aliases (`scripts/gen-aliases.sh`).
This module only has to elaborate; `scripts/audit.sh` checks every such
method (`tests/lean/X86FloatTest/NameCheck.lean`).
-/

open X86Float

namespace X86FloatTest.DotNotation

example (f : X86Float.Format) (n : Int) (h : n.natAbs < 2 ^ 64) (hf : 9 ≤ f.wide.e) :
    f.intWide n = f.wide := f.intWide_of_lt n h hf

example (c : X86Float.Spec.Cmp) : c.rflags.testBit 6 = (c == .eq || c == .unordered) :=
  c.rflags_zf

example (fl : X86Float.Flags) : Nat := fl.toNat

example (fl : X86Float.Flags) : fl ≤ fl := fl.le_refl

example (fl : X86Float.Flags) : (({} : Flags) ||| fl) = fl := fl.empty_or'

/-- The same methods under the core names of the types. -/
example (f : IEEEFloat.Format) (n : Int) (h : n.natAbs < 2 ^ 64) (hf : 9 ≤ f.wide.e) :
    f.intWide n = f.wide := f.intWide_of_lt n h hf

example (c : IEEEFloat.Spec.Cmp) : Nat := c.rflags

/-- A core method through the x86 type name. -/
example (f : X86Float.Format) : Format := f.wide

example (v : X86Float.Value Format.binary64) : X86Float.Value Format.binary64 := v.flipSign

end X86FloatTest.DotNotation
