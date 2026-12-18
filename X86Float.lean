/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat

-- The SSE/SSE2/FMA3 specification and its policy
public import X86Float.Policy
public import X86Float.Spec.NaN
public import X86Float.Spec.Ops

-- The API, the MXCSR environment and the comparison predicates
public import X86Float.API
public import X86Float.APIHalf
public import X86Float.Env
public import X86Float.APIEnv
public import X86Float.CmpPred

-- The reference and fast implementations, and the native path
public import X86Float.Ref.Ops
public import X86Float.Ref.Correct
public import X86Float.Fast.Csimp
public import X86Float.Fast.C
public import X86Float.Fast.Env
public import X86Float.Native

-- Literals and printing
public import X86Float.Literal.API
public import X86Float.Literal.Bridge

-- Theory
public import X86Float.Theory.Policy
public import X86Float.Theory.Env
public import X86Float.Theory.APIEnv
public import X86Float.Theory.Representable
public import X86Float.Theory.ClassTables
public import X86Float.Theory.NaNRel
public import X86Float.Theory.QuietNaN
public import X86Float.Theory.Compare
public import X86Float.Theory.ToIntBasic
public import X86Float.Theory.ToInt
public import X86Float.Theory.SqrtNoTie
public import X86Float.Theory.Identities
public import X86Float.Theory.SignLaws
public import X86Float.Theory.Scaling
public import X86Float.Theory.DoubleRounding

-- The C view and the instruction-sequence consumer facts
public import X86Float.C
public import X86Float.C.Int128
public import X86Float.C.Permitted
public import X86Float.Consumer.Basic
public import X86Float.Consumer.UIntToFloat
public import X86Float.Consumer.FloatToUInt
public import X86Float.Consumer.ViaF64
public import X86Float.Consumer.Masks
public import X86Float.Consumer.MinMax

-- Lean core's `Float` and `Float32`
public import X86Float.LeanFloat
public import X86Float.LeanFloatSInt

-- x87 extended precision and `long double`
public import X86Float.X87.Policy
public import X86Float.X87.Spec
public import X86Float.X87.Ext
public import X86Float.X87.Arith
public import X86Float.X87.RefArith
public import X86Float.X87.Ref
public import X86Float.X87.Theory
public import X86Float.X87.TheoryArith
public import X86Float.X87.FastBasic
public import X86Float.X87.FastConv
public import X86Float.X87.FastOfInt
public import X86Float.X87.FastStore
public import X86Float.X87.FastInt
public import X86Float.X87.FastRound
public import X86Float.X87.FastAdd
public import X86Float.X87.FastMul
public import X86Float.X87.FastDiv
public import X86Float.X87.FastSqrt
public import X86Float.X87.FastArith
public import X86Float.X87.FastFma
public import X86Float.X87.FastCmp
public import X86Float.X87.FastPCRound
public import X86Float.X87.FastPC
public import X86Float.X87.FastPCSqrt
public import X86Float.X87.FastExec
public import X86Float.X87.API
public import X86Float.X87.Csimp
public import X86Float.X87.Literal
public import X86Float.X87.Print
public import X86Float.X87.Env
public import X86Float.X87.PC
public import X86Float.X87.Exec
public import X86Float.X87.TheoryExec
public import X86Float.X87.APIEnv
public import X86Float.Consumer.X87
public import X86Float.C.LongDouble.Policy
public import X86Float.C.LongDouble
public import X86Float.C.LongDouble.Permitted

/-!
# X86Float: the x86-64 layer

Scalar SSE/SSE2 and FMA3 floating point under the MXCSR, and the x87
80-bit extended format, following the Intel SDM:

* `X86Float.x86Policy`: the `IEEEFloat.Policy` of SSE with exceptions
  masked (`X86Float/Policy.lean`); the operations are `IEEEFloat.Spec.*`
  at that policy, and the x86-only ones (`min`, `max`, the FMA3 forms,
  `rflags`, `cvttLo`/`cvttHi`) are in `X86Float.SSE`;
* `X86Float.F32`/`F64`: the binary32 and binary64 API on the value types
  `IEEEFloat.F32`/`F64` (`IEEEFloat/Types.lean`): `F64.add`,
  `F64.addWith rm`, conversions and comparisons, with classification,
  `neg` and `abs` the value types' own; `X86Float.F16`/`BF16`: binary16 and
  bfloat16 on `IEEEFloat.F16`/`BF16` in the same way (`X86Float/APIHalf.lean`);
* `X86Float.Env`, `F64.addEnv` and so on: the MXCSR (rounding control,
  FTZ, DAZ, masks, sticky flags) and faults for unmasked exceptions
  (`X86Float/APIEnv.lean`, `X86Float/Theory/Env.lean`);
* `F32.cmpPred`/`F64.cmpPred`: the IEEE comparison predicates
  (`X86Float/CmpPred.lean`);
* `IEEEFloat.Ref.*` at `x86Policy`: the reference implementation in integer
  arithmetic, proved equal to the specification; `X86Float.Fast`: the fixed-width
  implementation that compiled code runs, through `@[csimp]` hooks
  (`X86Float/Fast/Csimp.lean`, `X86Float/Fast/CsimpHalf.lean`); `X86Float.Native`: the default-environment
  arithmetic and integer conversions on Lean core's `Float`/`Float32`;
* `X86Float.ofCLiteral`, `F64.ofCLiteral?`, `F32.ofCLiteral?`: C floating
  constants (`X86Float/Literal/API.lean`), and the printers through them
  (`X86Float/Literal/Bridge.lean`);
* `X86Float.Theory.*`: the x86 corollaries of the theory (class tables,
  comparisons, conversions to integer, identities, NaN rules);
* `X86Float.C`: the C view (`C.Double`, `C.Single`, `C.Int128`, the
  comparison predicates and `C.LongDouble`), its proofs against the core C
  contract (`X86Float/C/Permitted.lean`) and the instruction-sequence
  consumer facts (`X86Float.Consumer`);
* `X86Float/LeanFloat.lean`, `LeanFloatSInt.lean`: Lean core's `Float` and
  `Float32` against this model;
* `X86Float.X87`: the x87 format, its arithmetic, conversions, literals,
  printing, control word and execution (`X86Float/X87/`), and
  `C.LongDouble` on it; the public operations are on the value type
  `X87.Ext` (`X86Float/X87/API.lean`, `X86Float/X87/APIEnv.lean`).
-/
