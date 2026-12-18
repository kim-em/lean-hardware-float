/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.APIEnv.Basic
public import X86Float.Fast.Env

/-!
# Public API: binary32 and binary64 under the MXCSR, with their hooks

The definitions are in `X86Float/APIEnv/Basic.lean`; this module adds the
`@[csimp]` hooks (`X86Float/Fast/Env.lean`), so that code importing only
`X86Float.APIEnv` compiles every `…Env` form to the fast implementation.
-/
