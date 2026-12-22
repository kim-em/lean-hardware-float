/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat

-- The policy, the specification and the MXCSR environment
public import X86Float.Policy
public import X86Float.Spec.NaN
public import X86Float.Spec.Ops
public import X86Float.Env

-- The API: binary32 and binary64, binary16 and bfloat16, the MXCSR forms,
-- the comparison predicates
public import X86Float.API.Basic
public import X86Float.API
public import X86Float.APIHalf.Basic
public import X86Float.APIHalf
public import X86Float.APIEnv.Basic
public import X86Float.APIEnv
public import X86Float.CmpPred

-- The reference implementation at `x86Policy`
public import X86Float.Ref.Ops
public import X86Float.Ref.Correct

-- The fast implementation and its `@[csimp]` hooks
public import X86Float.Fast.Basic
public import X86Float.Fast.Special
public import X86Float.Fast.Add
public import X86Float.Fast.Mul
public import X86Float.Fast.Div
public import X86Float.Fast.Sqrt
public import X86Float.Fast.Fma
public import X86Float.Fast.Cmp
public import X86Float.Fast.Conv
public import X86Float.Fast.Cvtt
public import X86Float.Fast.Wrap
public import X86Float.Fast.API
public import X86Float.Fast.APIRest
public import X86Float.Fast.Csimp
public import X86Float.Fast.Half
public import X86Float.Fast.CsimpHalf
public import X86Float.Fast.Env
public import X86Float.RoundInt
public import X86Float.X87.RoundInt

-- The native path on Lean core's `Float` and `Float32`, and those types
-- against the model
public import X86Float.Native
public import X86Float.LeanFloat
public import X86Float.LeanFloatSInt

-- Literals, and the printers through the parser
public import X86Float.Literal.API
public import X86Float.Literal.Bridge

-- Theory
public import X86Float.Theory.Policy
public import X86Float.Theory.Env
public import X86Float.Theory.APIEnv
public import X86Float.Theory.ClassTables
public import X86Float.Theory.Representable
public import X86Float.Theory.QuietNaN
public import X86Float.Theory.Compare
public import X86Float.Theory.ToIntBasic
public import X86Float.Theory.ToInt
public import X86Float.Theory.SqrtNoTie
public import X86Float.Theory.Identities
public import X86Float.Theory.SignLaws
public import X86Float.Theory.Scaling
public import X86Float.Theory.DoubleRounding

-- The C view
public import X86Float.C.Basic
public import X86Float.C.Fast
public import X86Float.C
public import X86Float.C.Int128
public import X86Float.C.NaNRel
public import X86Float.C.Permitted
public import X86Float.C.LongDouble.Policy
public import X86Float.C.LongDouble
public import X86Float.C.Libm
public import X86Float.C.LongDouble.Permitted
public import X86Float.C.Strtod
public import X86Float.C.Printf
public import X86Float.C.Round
public import X86Float.C.LongDouble.Round

-- The consumer instruction sequences
public import X86Float.Consumer.Basic
public import X86Float.Consumer.UIntToFloat
public import X86Float.Consumer.FloatToUInt
public import X86Float.Consumer.ViaF64
public import X86Float.Consumer.Masks
public import X86Float.Consumer.MinMax
public import X86Float.Consumer.X87

-- x87 extended precision
public import X86Float.X87.Policy
public import X86Float.X87.Spec.Basic
public import X86Float.X87.Spec.Arith
public import X86Float.X87.Ext
public import X86Float.X87.API.Basic
public import X86Float.X87.API
public import X86Float.X87.Env
public import X86Float.X87.Exec.PC
public import X86Float.X87.Exec.Basic
public import X86Float.X87.APIEnv
public import X86Float.X87.Ref.Basic
public import X86Float.X87.Ref.Arith
public import X86Float.X87.Fast.Basic
public import X86Float.X87.Fast.Conv
public import X86Float.X87.Fast.OfInt
public import X86Float.X87.Fast.Store
public import X86Float.X87.Fast.Int
public import X86Float.X87.Fast.Round
public import X86Float.X87.Fast.Add
public import X86Float.X87.Fast.Mul
public import X86Float.X87.Fast.Div
public import X86Float.X87.Fast.Sqrt
public import X86Float.X87.Fast.Arith
public import X86Float.X87.Fast.Fma
public import X86Float.X87.Fast.Cmp
public import X86Float.X87.Fast.PCRound
public import X86Float.X87.Fast.PC
public import X86Float.X87.Fast.PCSqrt
public import X86Float.X87.Fast.Exec
public import X86Float.X87.Fast.Csimp
public import X86Float.X87.Spec.Scale
public import X86Float.X87.Fast.Scale
public import X86Float.X87.Ref.Scale
public import X86Float.X87.Scale
public import X86Float.X87.Literal.API
public import X86Float.X87.Literal.Print
public import X86Float.X87.Theory.Basic
public import X86Float.X87.Theory.Arith
public import X86Float.X87.Theory.Exec

/-!
# X86Float: the x86-64 layer

Scalar SSE/SSE2 and FMA3 floating point under the MXCSR, and the x87
80-bit extended format, following the Intel SDM.  `import X86Float` imports
every module of the library, and `IEEEFloat`.

* **Policy and specification.**  `X86Float.x86Policy` is the
  `IEEEFloat.Policy` of SSE with exceptions masked (`X86Float/Policy.lean`,
  the NaN rules in `X86Float/Spec/NaN.lean`); the operations are
  `IEEEFloat.Spec.*` at that policy, and the x86-only ones (`min`, `max`,
  the FMA3 forms, `rflags`, `cvttLo`/`cvttHi`) are `X86Float.SSE`
  (`X86Float/Spec/Ops.lean`).  `X86Float.Env` is the MXCSR: rounding
  control, FTZ, DAZ, the masks and the sticky flags, with faults for
  unmasked exceptions (`X86Float/Env.lean`).
* **API.**  `X86Float.F32`/`F64` on the value types `IEEEFloat.F32`/`F64`:
  `F64.add` in the default environment, `F64.addWith rm` with the flags,
  `F64.addEnv env` under the MXCSR (`X86Float/API.lean`,
  `X86Float/APIEnv.lean`); `X86Float.F16`/`BF16` on `IEEEFloat.F16`/`BF16`
  (`X86Float/APIHalf.lean`); the IEEE comparison predicates `F64.cmpPred`
  (`X86Float/CmpPred.lean`).  Classification, `neg` and `abs` are the value
  types' own.  Each façade module imports the definitions (`API/Basic.lean`,
  …) with their `@[csimp]` hooks, so that code importing only it compiles
  every operation to the implementation.
* **Implementation.**  The reference is `IEEEFloat.Ref.*` at `x86Policy`,
  in integer arithmetic (`X86Float/Ref/`).  Compiled code runs the
  fixed-width implementation `X86Float.Fast` (`X86Float/Fast/`) through the
  proved `@[csimp]` hooks of `Fast/Csimp.lean`, `Fast/CsimpHalf.lean` and
  `Fast/Env.lean`; in the default environment the binary32 and binary64
  arithmetic and integer conversions run Lean core's `Float`/`Float32`
  (`X86Float/Native.lean`).  `X86Float/LeanFloat.lean` and
  `LeanFloatSInt.lean` relate core's `Float` and `Float32` to the model.
* **Literals.**  `X86Float.ofCLiteral`, `F64.ofCLiteral?`, `F32.ofCLiteral?`
  read C floating constants (`X86Float/Literal/API.lean`), and the printers'
  round-trip, minimality and closeness theorems go through them
  (`X86Float/Literal/Bridge.lean`).
* **Theory.**  `X86Float/Theory/`: the policy is lawful, the environment
  theorems, class tables, NaN results, comparisons, conversions to integer,
  identities and sign laws, exact scaling and double rounding.
* **C view.**  `X86Float.C.Double`/`Single` with the target-independent
  `IEEEFloat.C.Double`/`Single`, `C.Int128` and `C.LongDouble`
  (`X86Float/C.lean`, `X86Float/C/`), their results permitted by the core C
  contract (`C/Permitted.lean`, `C/LongDouble/Permitted.lean`) and the
  payload-agnostic NaN relation (`C/NaNRel.lean`); `strtod`, `strtof` and
  `strtold` (`C/Strtod.lean`); the `printf` conversions (`C/Printf.lean`);
  the consumer instruction
  sequences and their facts (`X86Float/Consumer/`).
* **x87.**  `X86Float.X87`: the policy, the value type `X87.Ext` and its
  API (`X87/Ext.lean`, `X87/API.lean`), the specification of the
  conversions and the arithmetic (`X87/Spec/`), the environment and the
  full control word (`X87/Env.lean`, `X87/Exec/`, `X87/APIEnv.lean`), the
  reference and fast implementations (`X87/Ref/`, `X87/Fast/`), literals
  and printing (`X87/Literal/`) and the theory (`X87/Theory/`); C's
  `long double` on x86-64 is `C.LongDouble` on it.
-/
