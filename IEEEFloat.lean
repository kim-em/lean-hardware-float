/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.C.Basic
public import IEEEFloat.C.Conformance
public import IEEEFloat.C.NaNRel
public import IEEEFloat.C.Permitted
public import IEEEFloat.CmpPred
public import IEEEFloat.Core.Compare
public import IEEEFloat.Core.LeanFloat
public import IEEEFloat.Core.LeanFloatCompare
public import IEEEFloat.Core.LeanFloatInt
public import IEEEFloat.Core.LeanFloatSInt
public import IEEEFloat.Core.LeanFloatSize
public import IEEEFloat.Core.OfScientific
public import IEEEFloat.Core.Ops
public import IEEEFloat.Core.Round
public import IEEEFloat.Core.Sqrt
public import IEEEFloat.Core.ToInt
public import IEEEFloat.Explicit
public import IEEEFloat.Fast.Add
public import IEEEFloat.Fast.Basic
public import IEEEFloat.Fast.Bits
public import IEEEFloat.Fast.Classes
public import IEEEFloat.Fast.Cmp
public import IEEEFloat.Fast.Conv
public import IEEEFloat.Fast.Core
public import IEEEFloat.Fast.CoreWith
public import IEEEFloat.Fast.Div
public import IEEEFloat.Fast.Fma
public import IEEEFloat.Fast.Log2
public import IEEEFloat.Fast.Mul
public import IEEEFloat.Fast.NaNMask
public import IEEEFloat.Fast.NatBits
public import IEEEFloat.Fast.NatDiv
public import IEEEFloat.Fast.NatRound
public import IEEEFloat.Fast.NatSqrt
public import IEEEFloat.Fast.NatSum
public import IEEEFloat.Fast.Norm
public import IEEEFloat.Fast.Round
public import IEEEFloat.Fast.RoundP
public import IEEEFloat.Fast.RtoArith
public import IEEEFloat.Fast.Sqrt
public import IEEEFloat.Fast.ToInt
public import IEEEFloat.Fast.ToIntOpt
public import IEEEFloat.Fast.U128
public import IEEEFloat.Fast.Unpack
public import IEEEFloat.Format
public import IEEEFloat.Literal.Bounded
public import IEEEFloat.Literal.Bridge
public import IEEEFloat.Literal.Clinger
public import IEEEFloat.Literal.Convert
public import IEEEFloat.Literal.ConvertCorrect
public import IEEEFloat.Literal.Digits
public import IEEEFloat.Literal.Grammar
public import IEEEFloat.Literal.HexPrint
public import IEEEFloat.Literal.Parse
public import IEEEFloat.Literal.ParseCorrect
public import IEEEFloat.Literal.RoundNat
public import IEEEFloat.Literal.RoundNatCorrect
public import IEEEFloat.Literal.Shortest
public import IEEEFloat.Literal.ShortestFast
public import IEEEFloat.Literal.Spec
public import IEEEFloat.Literal.Tiny
public import IEEEFloat.Literal.Value
public import IEEEFloat.Policy
public import IEEEFloat.Ref.Basic
public import IEEEFloat.Ref.BasicCorrect
public import IEEEFloat.Ref.Generic
public import IEEEFloat.Ref.Round
public import IEEEFloat.Ref.RoundCorrect
public import IEEEFloat.Spec.Basic
public import IEEEFloat.Spec.Bijection
public import IEEEFloat.Spec.Generic
public import IEEEFloat.Spec.Round
public import IEEEFloat.Spec.Value
public import IEEEFloat.Theory.BitFields
public import IEEEFloat.Theory.Cells
public import IEEEFloat.Theory.Characterisation
public import IEEEFloat.Theory.Compare
public import IEEEFloat.Theory.DefaultNaN
public import IEEEFloat.Theory.DoubleRounding
public import IEEEFloat.Theory.ErrorBounds
public import IEEEFloat.Theory.Explicit
public import IEEEFloat.Theory.Grid
public import IEEEFloat.Theory.IntOverflow
public import IEEEFloat.Theory.Monotone
public import IEEEFloat.Theory.PolicyBits
public import IEEEFloat.Theory.PolicyIndependence
public import IEEEFloat.Theory.Representable
public import IEEEFloat.Theory.RoundBasic
public import IEEEFloat.Theory.RoundInterval
public import IEEEFloat.Theory.SqrtNoTie
public import IEEEFloat.Theory.Tininess
public import IEEEFloat.Theory.ToInt

/-!
# IEEEFloat: the architecture-neutral core

Formats, encodings, decoded values and classification; `round` over `Rat`
in every mode, with either tininess rule; the exact results of the
operations, specified once, generically, in an architecture `Policy`;
literal conversion and printing; the reference and fixed-width rounding
machinery; and the general theory.  The architecture layers are the
`X86Float` and `AArch64Float` libraries.

The value types `F16`, `BF16`, `F32` and `F64` (`IEEEFloat.Types`) are
not imported here yet: they join this module when the architecture APIs
move from `BitVec` operands to them.  Until then `F64.isNaN` and the like,
under `open IEEEFloat X86Float`, would name both the architecture function
and the value-type one.
-/
