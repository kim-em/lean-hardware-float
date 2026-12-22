/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.C.Basic
public import IEEEFloat.C.Conformance
public import IEEEFloat.C.LibmExact
public import IEEEFloat.C.LibmPermitted
public import IEEEFloat.C.LibmSpec
public import IEEEFloat.C.LibmTheory
public import IEEEFloat.C.NaNRel
public import IEEEFloat.C.Permitted
public import IEEEFloat.C.Round
public import IEEEFloat.C.Types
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
public import IEEEFloat.Fast.Libm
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
public import IEEEFloat.Fast.RoundIntegral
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
public import IEEEFloat.Literal.Printf
public import IEEEFloat.Literal.PowTen
public import IEEEFloat.Literal.RoundNat
public import IEEEFloat.Literal.RoundNatCorrect
public import IEEEFloat.Literal.Shortest
public import IEEEFloat.Literal.ShortestFast
public import IEEEFloat.Literal.ShortestInc
public import IEEEFloat.Literal.Spec
public import IEEEFloat.Literal.Strtod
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
public import IEEEFloat.Spec.RoundIntegral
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
public import IEEEFloat.Theory.RoundIntegral
public import IEEEFloat.Theory.RoundInterval
public import IEEEFloat.Theory.SqrtNoTie
public import IEEEFloat.Theory.Tininess
public import IEEEFloat.Theory.ToInt
public import IEEEFloat.Types

/-!
# IEEEFloat: the architecture-neutral core

What every architecture layer shares.  `import IEEEFloat` imports every
module of the library.  The architecture layers are the `X86Float` and
`AArch64Float` libraries.

* **Formats and values.**  `Format`, the encodings `Bits f`, decoded
  values and classification (`IEEEFloat/Format.lean`, `IEEEFloat/Spec/`),
  and the value types `F16`, `BF16`, `F32`, `F64` and `F128`, which carry
  the encodings through the architecture APIs (`IEEEFloat/Types.lean`); the
  explicit-integer-bit encodings of the x87 format (`IEEEFloat/Explicit.lean`).
* **Specification.**  `round` over `Rat` in every mode, with either
  tininess rule, and the exact results of the operations, specified once,
  generically, in an architecture `Policy` (`IEEEFloat/Policy.lean`,
  `IEEEFloat/Spec/`); the IEEE comparison predicates (`IEEEFloat/CmpPred.lean`).
* **Implementations.**  The reference operations in exact integer
  arithmetic, proved equal to the specification for every policy
  (`IEEEFloat/Ref/`), and the fixed-width kernels the architectures' fast
  paths run (`IEEEFloat/Fast/`, the `Nat` kernels of binary128 in
  `Fast/Nat*.lean`).
* **Literals and printing.**  C floating constants, their exact conversion
  and the Clinger fast path; hex and shortest decimal printing; the
  grammar and conversion of `strtod` (C11 7.22.1.3, `Literal/Strtod.lean`)
  and the `printf` conversions (C11 7.21.6.1, `Literal/Printf.lean`)
  (`IEEEFloat/Literal/`).
* **The C view.**  The target-independent part of C11 Annex F: the
  classification, `copysign`, `fmin`/`fmax`, and C `double`/`float` on the
  value types (`IEEEFloat/C/Basic.lean`, `IEEEFloat/C/Types.lean`), and the
  core C contract, the results C permits (`IEEEFloat/C/Permitted.lean`,
  `C/Conformance.lean`, `C/NaNRel.lean`).
* **Lean core's `Float`.**  `Float` and `Float32` against the model
  (`IEEEFloat/Core/`).
* **Theory.**  The general theory: bit fields, the rounding grid and
  intervals, monotonicity, error bounds, double rounding, representability,
  policy independence, tininess, conversions to integer (`IEEEFloat/Theory/`).
-/
