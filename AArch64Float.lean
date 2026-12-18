/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat
public import AArch64Float.Env
public import AArch64Float.Policy
public import AArch64Float.Spec
public import AArch64Float.EnvOps
public import AArch64Float.API
public import AArch64Float.Theory
public import AArch64Float.Theory.Unpack
public import AArch64Float.Theory.Compare
public import AArch64Float.Theory.ToInt
public import AArch64Float.Theory.ClassTables
public import AArch64Float.Theory.Identities
public import AArch64Float.APIEnv
public import AArch64Float.Ref
public import AArch64Float.Fast
public import AArch64Float.FastAPI
public import AArch64Float.Csimp
public import AArch64Float.Native
public import AArch64Float.C
public import AArch64Float.C.Permitted
public import AArch64Float.C.Int128
public import AArch64Float.Consumer
public import AArch64Float.C.NaNRel
public import AArch64Float.Theory.BFCvt
public import AArch64Float.Theory.Env
public import AArch64Float.Theory.EnvAPI
public import AArch64Float.LeanFloat
public import AArch64Float.LeanFloatSInt
public import AArch64Float.Literal
public import AArch64Float.F128
public import AArch64Float.C.LongDoublePermitted

/-!
# AArch64Float: the AArch64 layer

The A64 scalar floating-point instructions, following the Arm Architecture
Reference Manual's pseudocode (DDI 0487), and binary128 `long double`:

* `AArch64Float.Env`: the modelled FPCR (`RMode`, `FZ`, `FZ16`, `DN`, `AHP`
  and the trap enables; `AH = FIZ = NEP = 0`), `Env.default`, and the
  FPCR/FPSR bit layouts (`Env.ofFPCR`, `Env.toFPCR`, `fpsrOfFlags`);
* `AArch64Float.aarch64Policy env`: the `IEEEFloat.Policy` of A64 under
  that FPCR, and `fcvtPolicy` (`fcvt` ignores `FZ16`);
* `AArch64Float.Spec`: every A64 instruction in scope, generic in the
  format, returning the result bits and the FPSR flags;
* `AArch64Float.EnvOps`, `Outcome.Permitted`: trapped exceptions;
* `AArch64Float.F16`/`F32`/`F64`: the API on the value types
  `IEEEFloat.F16`/`BF16`/`F32`/`F64` (`AArch64Float/API.lean`): `F64.add`
  in the default environment, `F64.addWith rm` with the flags,
  `F64.addEnv env` with traps; classification, `neg` and `abs` are the
  value types' own.  With the default-environment projections of the
  environment forms (`AArch64Float/APIEnv.lean`) and the comparison
  predicates (`F64.cmpPred`, `AArch64Float/CmpPred.lean`);
* how it runs: the API is definitionally the specification, and compiled
  code runs the fast implementation in integer arithmetic
  (`AArch64Float.Fast`, through `FastAPI` and the `@[csimp]` hooks of
  `AArch64Float/Csimp.lean`), with `AArch64Float.Ref` as its fallback for
  the cases it does not cover; in the default environment the arithmetic and
  integer conversions of `F32`/`F64` run Lean core's `Float`/`Float32`
  (`AArch64Float/Native.lean`);
* `AArch64Float.Ref`: the reference implementation in integer arithmetic,
  proved equal to the specification (`Ref.fadd_eq_spec`, …); the AHP
  conversions run in integer arithmetic (`AArch64Float/RefAHP.lean`);
* `AArch64Float.Theory.*`: the A64 corollaries of the theory: unpacking
  (`Unpack`), `fcmp`/`fcmpe` and the IEEE predicates (`Compare`), the
  saturating conversions to integer (`ToInt`), the special-value class
  tables (`ClassTables`), algebraic identities (`Identities`), the FPCR/FPSR
  environment theorems (`Env`, `EnvAPI`) and `bfcvt` (`BFCvt`);
* `F64.ofCLiteral?`, `F32.ofCLiteral?`: C floating constants, with
  tininess before rounding (`AArch64Float/Literal.lean`);
* `AArch64Float.C`: the C view on A64 (`Double`/`Single`, `C.Int128`, the
  comparison predicates and `C.LongDouble`), the proofs that its results
  are permitted by the core C contract (`AArch64Float/C/Permitted.lean`,
  `C/LongDoublePermitted.lean`), the payload-agnostic NaN relation
  (`AArch64Float/C/NaNRel.lean`) and the single-instruction consumer facts
  (`AArch64Float.Consumer`);
* `AArch64Float.F128`: binary128, C's `long double` on AArch64: its policy,
  operations on `IEEEFloat.F128`, fast implementation, literals and printing
  (`AArch64Float/F128/`);
* `AArch64Float/LeanFloat.lean`, `LeanFloatSInt.lean`: Lean core's `Float`
  and `Float32` against the A64 model.
-/
