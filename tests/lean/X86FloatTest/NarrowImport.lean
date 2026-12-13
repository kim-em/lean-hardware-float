/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C

/-!
# Equation lemmas under a narrow import

A downstream `module` that imports only `X86Float.C` (not `X86Float`) still
finds the pre-split equation lemmas of the definitions there: the generated
aliases of a moved definition's equation lemmas live in the module that
defines it.  `scripts/audit.sh` checks every baseline equation lemma this
way (`NameCheck.lean`); this file is the compiled example.
-/

open X86Float

example : type_of% @X86Float.C.fmin.eq_1 := @X86Float.C.fmin.eq_1
example : type_of% @X86Float.C.fmax.eq_1 := @X86Float.C.fmax.eq_1
example : type_of% @X86Float.C.copysign.eq_1 := @X86Float.C.copysign.eq_1

-- usable as a rewrite rule
example {f : Format} (a : Bits f) (h : a.isNaN = false) : C.fmin a a = a := by
  rw [X86Float.C.fmin.eq_1]
  simp [h]
