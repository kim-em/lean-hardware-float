/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Ext
public import X86Float.X87.Fast.Scale

open IEEEFloat

@[expose] public section

/-!
# Public API: `fscale`, `fxtract`, `fprem` and `fprem1` on `X87.Ext`

The operations of `X86Float/X87/Spec/Scale.lean` on the two-word value
type, each defined as the specification on `toBits`, with its `@[csimp]`
hook to the fast form of `X86Float/X87/Fast/Scale.lean`.  Every exception is
masked and the precision control is extended.

* `Ext.fscaleWith rm x y`: `x · 2^trunc(y)` (`x` is `ST(0)`, `y` is `ST(1)`).
* `Ext.fxtractWith x`: the significand (the new `ST(0)`) and the exponent
  (the new `ST(1)`).
* `Ext.fpremWith x y`, `Ext.fprem1With x y`: the partial remainder of `x`
  (`ST(0)`) by `y` (`ST(1)`) and the condition codes (`RemCodes`), with the
  partial-reduction choice of the AMD test machine (`amdPartialN`);
  `Ext.fpremNWith`, `Ext.fprem1NWith` take the choice of `N` as a parameter.
-/

namespace X86Float
namespace X87

namespace Ext

/-- `fscale` in rounding mode `rm`: `x · 2^trunc(y)`, with the flags and `C1`. -/
def fscaleWith (rm : RoundingMode) (x y : Ext) : Ext × Status := lift (X87.fscale rm x.toBits y.toBits)

/-- `fxtract`: the significand and the exponent of `x`, with the flags. -/
def fxtractWith (x : Ext) : (Ext × Ext) × Status :=
  let r := X87.fxtract x.toBits
  ((ofBits r.1.1, ofBits r.1.2), r.2)

/-- `fprem` with the partial-reduction choice `nOf`. -/
def fpremNWith (nOf : PartialN) (x y : Ext) : Ext × RemCodes := lift (X87.fpremN nOf x.toBits y.toBits)

/-- `fprem1` with the partial-reduction choice `nOf`. -/
def fprem1NWith (nOf : PartialN) (x y : Ext) : Ext × RemCodes :=
  lift (X87.fprem1N nOf x.toBits y.toBits)

/-- `fprem` as on the AMD test machine. -/
def fpremWith (x y : Ext) : Ext × RemCodes := lift (X87.fprem x.toBits y.toBits)

/-- `fprem1` as on the AMD test machine. -/
def fprem1With (x y : Ext) : Ext × RemCodes := lift (X87.fprem1 x.toBits y.toBits)

end Ext

/-! ## The fast forms and the hooks -/

namespace Fast
namespace Ext

def fscaleWith (rm : RoundingMode) (x y : X87.Ext) : X87.Ext × Status :=
  X87.Ext.lift (fscaleF rm x.toBits y.toBits)

def fxtractWith (x : X87.Ext) : (X87.Ext × X87.Ext) × Status :=
  let r := fxtractF x.toBits
  ((X87.Ext.ofBits r.1.1, X87.Ext.ofBits r.1.2), r.2)

def fpremNWith (nOf : PartialN) (x y : X87.Ext) : X87.Ext × RemCodes :=
  X87.Ext.lift (fpremNF nOf x.toBits y.toBits)

def fprem1NWith (nOf : PartialN) (x y : X87.Ext) : X87.Ext × RemCodes :=
  X87.Ext.lift (fprem1NF nOf x.toBits y.toBits)

def fpremWith (x y : X87.Ext) : X87.Ext × RemCodes := X87.Ext.lift (fpremNF amdPartialN x.toBits y.toBits)

def fprem1With (x y : X87.Ext) : X87.Ext × RemCodes :=
  X87.Ext.lift (fprem1NF amdPartialN x.toBits y.toBits)

end Ext
end Fast

namespace Ext

@[csimp] theorem fscaleWith_eq_fast : @fscaleWith = @Fast.Ext.fscaleWith := by
  funext rm x y; simp only [fscaleWith, Fast.Ext.fscaleWith, Fast.fscaleF_eq_spec]
@[csimp] theorem fxtractWith_eq_fast : @fxtractWith = @Fast.Ext.fxtractWith := by
  funext x; simp only [fxtractWith, Fast.Ext.fxtractWith, Fast.fxtractF_eq_spec]
@[csimp] theorem fpremNWith_eq_fast : @fpremNWith = @Fast.Ext.fpremNWith := by
  funext n x y; simp only [fpremNWith, Fast.Ext.fpremNWith, Fast.fpremNF_eq_spec]
@[csimp] theorem fprem1NWith_eq_fast : @fprem1NWith = @Fast.Ext.fprem1NWith := by
  funext n x y; simp only [fprem1NWith, Fast.Ext.fprem1NWith, Fast.fprem1NF_eq_spec]
@[csimp] theorem fpremWith_eq_fast : @fpremWith = @Fast.Ext.fpremWith := by
  funext x y; simp only [fpremWith, Fast.Ext.fpremWith, Fast.fpremNF_eq_spec, X87.fprem]
@[csimp] theorem fprem1With_eq_fast : @fprem1With = @Fast.Ext.fprem1With := by
  funext x y; simp only [fprem1With, Fast.Ext.fprem1With, Fast.fprem1NF_eq_spec, X87.fprem1]

end Ext

end X87
end X86Float
