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
public import AArch64Float.F128
public import AArch64Float.C.LongDoublePermitted

@[expose] public section

/-!
# AArch64Float: the AArch64 layer

The A64 scalar floating-point instructions (PLAN.md, milestones 11–16),
following the Arm Architecture Reference Manual's pseudocode (DDI 0487):

* `AArch64Float.Env`: the modelled FPCR (`RMode`, `FZ`, `FZ16`, `DN`, `AHP`
  and the trap enables; `AH = FIZ = NEP = 0`), `Env.default`, and the
  FPCR/FPSR bit layouts (`Env.ofFPCR`, `Env.toFPCR`, `fpsrOfFlags`);
* `AArch64Float.aarch64Policy env`: the `IEEEFloat.Policy` of A64 under
  that FPCR, and `fcvtPolicy` (`fcvt` ignores `FZ16`);
* `AArch64Float.Spec`: every A64 instruction in scope, generic in the
  format, returning the result bits and the FPSR flags;
* `AArch64Float.EnvOps`, `Outcome.Permitted`: trapped exceptions;
* `AArch64Float.F16`/`F32`/`F64`: the API on `BitVec 16/32/64`;
* `AArch64Float.Theory.*`: the A64 corollaries of the theory: unpacking
  (`Unpack`), `fcmp`/`fcmpe` and the IEEE predicates (`Compare`), the
  saturating conversions to integer (`ToInt`), the special-value class
  tables (`ClassTables`) and algebraic identities (`Identities`);
* `AArch64Float.Ref`: the reference implementation in integer arithmetic,
  proved equal to the specification (`Ref.fadd_eq_spec`, …), which the API
  runs through the `@[csimp]` hooks of `AArch64Float/Csimp.lean`; the AHP
  conversions run in integer arithmetic (`AArch64Float/RefAHP.lean`);
* `AArch64Float/Theory/Env.lean`, `Theory/EnvAPI.lean`: the FPCR/FPSR
  environment theorems (flag accumulation, what each instruction reads of
  FPCR, `DN`, `FZ`/`FZ16`, `AHP`, `UFE`, traps, the default environment);
* `AArch64Float.C`: the C view on A64 (`Double`/`Single`), the proofs that
  its results are permitted by the core C contract
  (`AArch64Float/C/Permitted.lean`), and the single-instruction consumer
  facts (`AArch64Float.Consumer`);
* `AArch64Float/Theory/BFCvt.lean`: `bfcvt` and the FPCR (the controls it
  reads, `FZ`, `DN`, rounding, flags and traps).
-/
