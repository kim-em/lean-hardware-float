/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Bounded
public import IEEEFloat.Literal.Parse
public import IEEEFloat.Literal.Grammar
public import X86Float.Literal.Clinger

open IEEEFloat

@[expose] public section

/-! The bounded scan-and-convert is architecture-neutral and lives in `IEEEFloat.Literal.Bounded`. -/

/-! ## The Clinger fast path in the bounded scan

The core `LitConv.DLit.toBits` and `Literal.parseToBits` were compiled
before `X86Float/Literal/Clinger.lean`, so they finish a decimal with
`ofDecimalImpl`.  These copies are compiled after its `@[csimp]` lemma and
finish with `ofDecimalFast`; the x86 string parsers
(`X86Float/Literal/API.lean`) call `DLit.toBitsFast`, and the `@[csimp]`
lemmas below route code compiled after this file the same way. -/

namespace X86Float.LitConv
open IEEEFloat.LitConv

/-- `IEEEFloat.LitConv.DLit.toBits` finishing a decimal with the Clinger
fast path. -/
def DLit.toBitsFast (f : Format) (rm : RoundingMode) (l : DLit) : Bits f × Flags :=
  IEEEFloat.LitConv.DLit.toBitsWith ofDecimalFast f rm l

theorem DLit.toBitsFast_eq (f : Format) (rm : RoundingMode) (l : DLit) :
    DLit.toBitsFast f rm l = IEEEFloat.LitConv.DLit.toBits f rm l :=
  IEEEFloat.LitConv.DLit.toBitsWith_eq (fun f rm m e => ofDecimalFast_eq f rm m e) f rm l

@[csimp] theorem DLit.toBits_eq_toBitsFast :
    @IEEEFloat.LitConv.DLit.toBits = @DLit.toBitsFast := by
  funext f rm l; exact (DLit.toBitsFast_eq f rm l).symm

/-- `IEEEFloat.Literal.parseToBits` with bounded work and the Clinger fast
path. -/
def parseToBitsFast (f : Format) (rm : RoundingMode) (s : String) :
    Except ParseError (Bits f × Flags) := do
  let l ← parseCFloatDs s
  pure (DLit.toBitsFast f rm l)

@[csimp] theorem parseToBits_eq_fast :
    @IEEEFloat.Literal.parseToBits = @parseToBitsFast := by
  funext f rm s
  rw [IEEEFloat.Literal.parseToBits_eq_impl]
  unfold IEEEFloat.Literal.parseToBitsImpl parseToBitsFast
  simp only [DLit.toBitsFast_eq]

end X86Float.LitConv
