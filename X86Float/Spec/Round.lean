/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Round
public import X86Float.Spec.Value

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Spec.Round`; this module has the x86-specific rest.  The MXCSR encoding of the flags, `Flags.toNat`/`ofNat`, is x86-specific and stays here. -/

/-! ## The MXCSR encoding of the flags (x86-specific) -/

namespace X86Float.Flags
open IEEEFloat.Flags

/-- The flags as MXCSR bits 0–5. -/
def toNat (fl : Flags) : Nat :=
  (if fl.invalid then 1 else 0) + (if fl.denormal then 2 else 0) +
  (if fl.divByZero then 4 else 0) + (if fl.overflow then 8 else 0) +
  (if fl.underflow then 16 else 0) + (if fl.precision then 32 else 0)

def ofNat (n : Nat) : Flags :=
  ⟨n % 2 = 1, n / 2 % 2 = 1, n / 4 % 2 = 1, n / 8 % 2 = 1, n / 16 % 2 = 1, n / 32 % 2 = 1⟩

end X86Float.Flags

