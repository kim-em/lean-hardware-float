/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat

-- The FPCR model, the policy, the specification and trapped exceptions
public import AArch64Float.Env
public import AArch64Float.Policy
public import AArch64Float.Spec.Ops
public import AArch64Float.EnvOps

-- The API and the comparison predicates
public import AArch64Float.API.Basic
public import AArch64Float.API
public import AArch64Float.CmpPred

-- The reference implementation
public import AArch64Float.Ref.AHP
public import AArch64Float.Ref.Ops

-- The fast implementation and its `@[csimp]` hooks
public import AArch64Float.Fast.Basic
public import AArch64Float.Fast.Values
public import AArch64Float.Fast.API
public import AArch64Float.Fast.Csimp
public import AArch64Float.RoundInt

-- The native path on Lean core's `Float` and `Float32`, and those types
-- against the model
public import AArch64Float.Native
public import AArch64Float.LeanFloat
public import AArch64Float.LeanFloatSInt

-- Literals
public import AArch64Float.Literal.API

-- Theory
public import AArch64Float.Theory.Policy
public import AArch64Float.Theory.Unpack
public import AArch64Float.Theory.QuietNaN
public import AArch64Float.Theory.Compare
public import AArch64Float.Theory.ToInt
public import AArch64Float.Theory.ClassTables
public import AArch64Float.Theory.Identities
public import AArch64Float.Theory.BFCvt
public import AArch64Float.Theory.APIEnv
public import AArch64Float.Theory.Env
public import AArch64Float.Theory.Untrapped

-- The C view and the consumer facts
public import AArch64Float.C.Basic
public import AArch64Float.C
public import AArch64Float.C.Int128
public import AArch64Float.C.MinMax
public import AArch64Float.C.Permitted
public import AArch64Float.C.NaNRel
public import AArch64Float.C.LongDouble.Basic
public import AArch64Float.C.LongDouble.Fast
public import AArch64Float.C.LongDouble
public import AArch64Float.C.LongDouble.Permitted
public import AArch64Float.C.Strtod
public import AArch64Float.C.Printf
public import AArch64Float.C.Round
public import AArch64Float.C.Libm
public import AArch64Float.Consumer

-- binary128, C's `long double`
public import AArch64Float.F128.Policy
public import AArch64Float.F128.Basic
public import AArch64Float.F128.Fast.Basic
public import AArch64Float.F128.Fast.API
public import AArch64Float.F128.Fast.Csimp
public import AArch64Float.F128.RoundInt
public import AArch64Float.F128.Theory
public import AArch64Float.F128.Literal.API
public import AArch64Float.F128.Literal.Print
public import AArch64Float.F128

/-!
# AArch64Float: the AArch64 layer

The A64 scalar floating-point instructions, following the Arm Architecture
Reference Manual's pseudocode (DDI 0487), and binary128 `long double`.
`import AArch64Float` imports every module of the library, and `IEEEFloat`.

* **FPCR, policy and specification.**  `AArch64Float.Env` is the modelled
  FPCR (`RMode`, `FZ`, `FZ16`, `DN`, `AHP` and the trap enables;
  `AH = FIZ = NEP = 0`), with `Env.default` and the FPCR/FPSR bit layouts
  (`Env.ofFPCR`, `Env.toFPCR`, `fpsrOfFlags`; `AArch64Float/Env.lean`).
  `aarch64Policy env` is the `IEEEFloat.Policy` of A64 under that FPCR, and
  `fcvtPolicy` that of `fcvt`, which ignores `FZ16`
  (`AArch64Float/Policy.lean`).  `AArch64Float.Spec` gives every A64
  instruction in scope, generic in the format, with the result bits and the
  FPSR flags (`AArch64Float/Spec/Ops.lean`); `AArch64Float.EnvOps` and
  `Outcome.Permitted` the trapped exceptions (`AArch64Float/EnvOps.lean`).
* **API.**  `AArch64Float.F16`/`F32`/`F64` on the value types
  `IEEEFloat.F16`/`BF16`/`F32`/`F64` (`AArch64Float/API.lean`): `F64.add`
  in the default environment, `F64.addWith rm` with the flags,
  `F64.addEnv env` with traps; the IEEE comparison predicates `F64.cmpPred`
  (`AArch64Float/CmpPred.lean`).  Classification, `neg` and `abs` are the
  value types' own.
* **Implementation.**  The API is definitionally the specification.
  `AArch64Float.Ref` is the reference implementation in integer arithmetic,
  proved equal to it (`Ref.fadd_eq_spec`, …; `AArch64Float/Ref/Ops.lean`),
  with the AHP conversions in integer arithmetic (`AArch64Float/Ref/AHP.lean`).
  Compiled code runs the fast implementation `AArch64Float.Fast`
  (`AArch64Float/Fast/`): the word kernels (`Fast/Basic.lean`), the API on
  them (`Fast/API.lean`) and the `@[csimp]` hooks (`Fast/Csimp.lean`), with
  the reference as its fallback for the cases the kernels do not cover; in
  the default environment the binary32 and binary64 arithmetic and integer
  conversions run Lean core's `Float`/`Float32` (`AArch64Float/Native.lean`).
  `AArch64Float/LeanFloat.lean` and `LeanFloatSInt.lean` relate core's
  `Float` and `Float32` to the model.
* **Literals.**  `F64.ofCLiteral?`, `F32.ofCLiteral?`: C floating constants,
  with tininess before rounding (`AArch64Float/Literal/API.lean`).
* **Theory.**  `AArch64Float/Theory/`: the policy is lawful and the default
  NaN (`Policy`), unpacking (`Unpack`), quiet NaN results (`QuietNaN`),
  `fcmp`/`fcmpe` and the IEEE predicates (`Compare`), the saturating
  conversions to integer (`ToInt`), the class tables (`ClassTables`),
  algebraic identities (`Identities`), `bfcvt` (`BFCvt`), and the FPCR/FPSR
  environment (`Env`, with the API in the default environment, `APIEnv`, and
  with no trap enabled, `Untrapped`).
* **C view.**  `AArch64Float.C.Double`/`Single` with the target-independent
  `IEEEFloat.C.Double`/`Single`, `C.Int128` and `C.LongDouble` on binary128
  (`AArch64Float/C.lean`, `AArch64Float/C/`), their results permitted by
  the core C contract (`C/Permitted.lean`, `C/LongDouble/Permitted.lean`),
  `fminnm`/`fmaxnm` as C `fmin`/`fmax` (`C/MinMax.lean`), the
  payload-agnostic NaN relation (`C/NaNRel.lean`), `strtod`, `strtof` and
  `strtold` (`C/Strtod.lean`), the `printf` conversions (`C/Printf.lean`)
  and the single-instruction
  consumer facts (`AArch64Float/Consumer.lean`).
* **binary128.**  `AArch64Float.F128`, C's `long double` on AArch64: its
  policy, the operations on `IEEEFloat.F128`, the fast implementation,
  literals and printing, and the theory (`AArch64Float/F128.lean`,
  `AArch64Float/F128/`).
-/
