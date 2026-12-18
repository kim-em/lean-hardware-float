/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import IEEEFloat
import X86Float

open IEEEFloat

/-!
# The generic operations under policies other than x86's (block `policy`)

Exhaustive over the tiny format `tiny33` (all operand pairs, every rounding
mode), for `add sub mul div` and `sqrt`:

* **NaN rules:** `x86Policy` with its NaN rules replaced by different
  lawful ones (`altNaN`: a signalling NaN before a quiet one, regardless of
  position; default NaN with sign 0) gives the same bits and flags as
  `x86Policy` on non-NaN operands whenever the x86 result is not a NaN
  (`IEEEFloat.Spec.add_indep`, checked at run time), and the results differ
  on some (quiet, signalling) operand pair, where the two rules select
  different operands (so the operand-selection rule is exercised);
* **tininess:** `x86Policy` with tininess before rounding gives the same
  bits, and the same flags except underflow; and on the rationals
  `±n · 2^k`, `Ref.roundWith` equals `roundWith` for both rules
  (`Ref.roundWith_eq`);
* **exact tiny underflow:** with `exactTinyUnderflow`, the bits are x86's
  and underflow is raised also for an exact subnormal result;
* **conversion hook:** a hook replaces the generic conversion exactly
  where it returns `some`;
* **reference operations:** the policy-generic reference operations
  (`IEEEFloat.Ref.add P`, …) equal the generic specification under every
  policy above and one combining them (`IEEEFloat.Ref.add_eq_spec`, checked at
  run time);
* **comparisons:** `eq`, `lt`, `le`, `unordered` at `x86Policy` agree with
  the integer comparison `Ref.cmp` and the x86 flags written out;
  with input flushing a subnormal compares as the zero of its sign (the
  smallest subnormal equals `+0`), adding the flushing flags;
* **flushing:** with input flushing, a subnormal operand behaves as the
  zero of its sign, adding the flushing flags; with output flushing, every
  result that is not tiny, exact signed zeros included, is unchanged, and a tiny
  nonzero result is a zero with the flushing flag (and the operand denormal flag).
-/

open X86Float

namespace HardwareFloatTest.PolicyTest

open IEEEFloat (Policy NaNRules Tininess)

def fmt : Format := Format.tiny33

/-- A signalling NaN operand first, then a quiet one; quieted; invalid iff signalling. -/
def altSelect {f : Format} (ops : List (Bits f)) : Option (Bits f × Flags) :=
  match ops.find? Bits.isSNaN, ops.find? Bits.isNaN with
  | some n, _ => some (Bits.quiet n, { invalid := true })
  | none, some n => some (n, {})
  | none, none => none

def altNaN : NaNRules where
  nan1 a := altSelect [a]
  nan2 a b := altSelect [a, b]
  nan3 x y z := altSelect [x, y, z]
  defaultNaN f := encode (Value.nan false (Value.quietBit f))
  convert src dst a := NaN.convert src dst a

def altP : Policy := { x86Policy with nan := altNaN }
def beforeP : Policy := { x86Policy with tininess := .beforeRounding }
def flushInP : Policy := { x86Policy with flushInput := fun _ => some { denormal := true } }
def flushOutP : Policy := { x86Policy with flushOutput := fun _ => some { underflow := true } }
def exactTinyP : Policy := { x86Policy with exactTinyUnderflow := true }
/-- The result of `hookP` for an infinity: per rounding mode, so that a
conversion that does not forward its mode to the hook is caught. -/
def hookResult (rm : RoundingMode) (dst : Format) : Option (Bits dst × Flags) :=
  match rm with
  | .up => some (BitVec.allOnes dst.width >>> 1, { invalid := true })
  | .down => some (BitVec.allOnes dst.width >>> 2, { invalid := true, precision := true })
  | _ => none

/-- A conversion hook in the style of A64 alternative half precision: an
infinity converts to an all-ones finite pattern with invalid, a different one
in each directed mode, and the generic conversion otherwise. -/
def hookP : Policy :=
  { x86Policy with
    convertHook := fun rm _ dst a => if a.isInf then hookResult rm dst else none }

/-- A saturating integer invalid result (as on A64): `0` or all ones by sign. -/
def satP : Policy :=
  { x86Policy with
    intInvalid := fun _ w a => (if a.sign then 0#w else BitVec.allOnes w, { invalid := true }) }

def modes : List RoundingMode := [.nearestEven, .nearestAway, .up, .down, .towardZero, .odd]

def bits : List (Bits fmt) := (List.range (2 ^ fmt.width)).map (BitVec.ofNat _)

def bin : List (String × (Policy → RoundingMode → Bits fmt → Bits fmt → Bits fmt × Flags)) :=
  [("add", fun P rm a b => IEEEFloat.Spec.add P fmt rm a b),
   ("sub", fun P rm a b => IEEEFloat.Spec.sub P fmt rm a b),
   ("mul", fun P rm a b => IEEEFloat.Spec.mul P fmt rm a b),
   ("div", fun P rm a b => IEEEFloat.Spec.div P fmt rm a b),
   ("sqrt", fun P rm a _ => IEEEFloat.Spec.sqrt P fmt rm a)]

/-- The policy-generic reference operations, against `bin`. -/
def binRef : List (Policy → RoundingMode → Bits fmt → Bits fmt → Bits fmt × Flags) :=
  [fun P rm a b => IEEEFloat.Ref.add P fmt rm a b,
   fun P rm a b => IEEEFloat.Ref.sub P fmt rm a b,
   fun P rm a b => IEEEFloat.Ref.mul P fmt rm a b,
   fun P rm a b => IEEEFloat.Ref.div P fmt rm a b,
   fun P rm a _ => IEEEFloat.Ref.sqrt P fmt rm a]

def policies : List (String × Policy) :=
  [("x86", x86Policy), ("altNaN", altP), ("before", beforeP), ("flushIn", flushInP),
   ("flushOut", flushOutP), ("exactTiny", exactTinyP),
   ("all", { x86Policy with
      tininess := .beforeRounding
      flushInput := fun _ => some { denormal := true }
      flushOutput := fun _ => some { underflow := true }
      exactTinyUnderflow := true
      denormalOperand := false })]

def cmps : List (String × (Policy → Bits fmt → Bits fmt → Bool × Flags)) :=
  [("eq", fun P a b => IEEEFloat.Spec.eq P fmt a b), ("lt", fun P a b => IEEEFloat.Spec.lt P fmt a b),
   ("le", fun P a b => IEEEFloat.Spec.le P fmt a b),
   ("unordered", fun P a b => IEEEFloat.Spec.unordered P fmt a b)]

def withoutUnderflow (fl : Flags) : Flags := { fl with underflow := false }

def zeroOf (s : Bool) : Bits fmt := encode (Value.zero s)

def check : IO (Nat × Nat) := do
  let mut checked := 0
  let mut failures := 0
  let mut nanDiffers := 0
  let mut underflowDiffers := 0
  IO.println "generic operations under other policies (tiny33)"
  for (name, op) in bin do
    for rm in modes do
      for a in bits do
        for b in bits do
          let x := op x86Policy rm a b
          -- NaN rules
          let y := op altP rm a b
          let nonNaN := !a.isNaN && !b.isNaN
          if nonNaN && !x.1.isNaN then
            checked := checked + 1
            if x != y then
              failures := failures + 1
              IO.println s!"  FAIL nan-indep {name} {repr rm} {a.toNat} {b.toNat}"
          else if x != y && (a.isQNaN && b.isSNaN) then
            -- the two rules select different operands: x86 the first (quiet)
            -- one, the alternative the signalling one
            nanDiffers := nanDiffers + 1
          -- tininess
          let t := op beforeP rm a b
          checked := checked + 1
          if t.1 != x.1 || withoutUnderflow t.2 != withoutUnderflow x.2 then
            failures := failures + 1
            IO.println s!"  FAIL tininess {name} {repr rm} {a.toNat} {b.toNat}"
          if t.2.underflow != x.2.underflow then underflowDiffers := underflowDiffers + 1
          -- input flushing: the same as on the flushed operands, plus the flag
          let fa := if a.isSubnormal then zeroOf a.sign else a
          let fb := if b.isSubnormal then zeroOf b.sign else b
          let i := op flushInP rm a b
          let e := op x86Policy rm fa fb
          let sub := a.isSubnormal || (name != "sqrt" && b.isSubnormal)
          checked := checked + 1
          if i != (e.1, e.2 ||| { denormal := sub }) then
            failures := failures + 1
            IO.println s!"  FAIL flushIn {name} {repr rm} {a.toNat} {b.toNat}"
          -- output flushing: a tiny nonzero exact result becomes a signed
          -- zero with the flushing flag (and the operand denormal flag).  Under x86 that is an underflow (tiny and
          -- inexact; the rounded value may even be the smallest normal) or
          -- an exact subnormal result
          let o := op flushOutP rm a b
          let tiny := x.1.isSubnormal || x.2.underflow
          checked := checked + 1
          if tiny then
            if o != (zeroOf x.1.sign, { denormal := x.2.denormal, underflow := true }) then
              failures := failures + 1
              IO.println s!"  FAIL flushOut {name} {repr rm} {a.toNat} {b.toNat}"
          else if o != x then
            -- everything else, exact signed zeros included, is unchanged
            failures := failures + 1
            IO.println s!"  FAIL flushOut {name} {repr rm} {a.toNat} {b.toNat}"
          -- exact tiny underflow: the same bits; underflow also for an exact
          -- tiny (that is, subnormal) result
          let u := op exactTinyP rm a b
          checked := checked + 1
          if u != (x.1, { x.2 with underflow := x.2.underflow || x.1.isSubnormal }) then
            failures := failures + 1
            IO.println s!"  FAIL exactTiny {name} {repr rm} {a.toNat} {b.toNat}"
  -- the generic reference operations equal the generic specification
  for (pn, P) in policies do
    for ((name, op), ref) in bin.zip binRef do
      for rm in modes do
        for a in bits do
          for b in bits do
            checked := checked + 1
            if ref P rm a b != op P rm a b then
              failures := failures + 1
              IO.println s!"  FAIL Ref {pn} {name} {repr rm} {a.toNat} {b.toNat}"
  -- comparisons: at x86Policy, against the integer comparison; with input
  -- flushing a subnormal compares as the zero of its sign, adding the flag
  for (name, c) in cmps do
    for a in bits do
      for b in bits do
        let x := c x86Policy a b
        -- independent oracle: the integer comparison, with the x86 flags written
        -- out (quiet `eq`/`unordered`, signalling `lt`/`le`; denormal for an
        -- ordered pair with a subnormal operand)
        let r := IEEEFloat.Ref.cmp fmt a b
        let den := !(a.isNaN || b.isNaN) && (a.isSubnormal || b.isSubnormal)
        let quiet : Flags := { invalid := a.isSNaN || b.isSNaN, denormal := den }
        let signaling : Flags := { invalid := a.isNaN || b.isNaN, denormal := den }
        let xs : Bool × Flags := match name with
          | "eq" => (r == .eq, quiet) | "lt" => (r == .lt, signaling)
          | "le" => (r == .lt || r == .eq, signaling)
          | _ => (r == .unordered, quiet)
        checked := checked + 1
        if x != xs then
          failures := failures + 1
          IO.println s!"  FAIL compare x86 {name} {a.toNat} {b.toNat}"
        let fa := if a.isSubnormal then zeroOf a.sign else a
        let fb := if b.isSubnormal then zeroOf b.sign else b
        let i := c flushInP a b
        let e := c x86Policy fa fb
        checked := checked + 1
        if i != (e.1, e.2 ||| { denormal := a.isSubnormal || b.isSubnormal }) then
          failures := failures + 1
          IO.println s!"  FAIL compare flushIn {name} {a.toNat} {b.toNat}"
  -- the smallest subnormal equals +0 under input flushing, with the flush flag only
  let tinySub : Bits fmt := 1#fmt.width
  checked := checked + 2
  if IEEEFloat.Spec.eq flushInP fmt tinySub (zeroOf false) != (true, { denormal := true }) ||
      IEEEFloat.Spec.eq x86Policy fmt tinySub (zeroOf false) != (false, { denormal := true }) then
    failures := failures + 1
    IO.println "  FAIL compare: subnormal against +0"
  -- the conversion hook, tiny33 to binary16: the mode reaches the hook, in
  -- `Spec.convert` and in `Ref.convert`
  for rm in modes do
    for a in bits do
      let g := IEEEFloat.Spec.convert x86Policy rm fmt Format.binary16 a
      let h := IEEEFloat.Spec.convert hookP rm fmt Format.binary16 a
      let hr := IEEEFloat.Ref.convert hookP rm fmt Format.binary16 a
      let want := if a.isInf then (hookResult rm Format.binary16).getD g else g
      checked := checked + 2
      if h != want then
        failures := failures + 1
        IO.println s!"  FAIL convertHook Spec {repr rm} {a.toNat}"
      if hr != want then
        failures := failures + 1
        IO.println s!"  FAIL convertHook Ref {repr rm} {a.toNat}"
  let infB : Bits fmt := encode (Value.inf false)
  checked := checked + 2
  if IEEEFloat.Spec.convert hookP .up fmt Format.binary16 infB ==
      IEEEFloat.Spec.convert hookP .down fmt Format.binary16 infB ||
    IEEEFloat.Ref.convert hookP .up fmt Format.binary16 infB ==
      IEEEFloat.Ref.convert hookP .down fmt Format.binary16 infB then
    failures := failures + 1
    IO.println "  FAIL convertHook: the hook result does not depend on the mode"
  -- float to integer: the generic reference equals the specification, for
  -- every policy (and a saturating invalid result), mode, signedness and width
  for (pn, P) in policies ++ [("saturating", satP)] do
    for rm in modes do
      for signed in [false, true] do
        for w in [3, 4, 8] do
          for a in bits do
            checked := checked + 1
            if IEEEFloat.Ref.toInt P fmt rm signed w a != IEEEFloat.Spec.toInt P fmt rm signed w a then
              failures := failures + 1
              IO.println s!"  FAIL Ref.toInt {pn} {repr rm} {signed} {w} {a.toNat}"
  -- the x86 truncation reference against the generic one at x86Policy
  for w in [3, 4, 8] do
    for a in bits do
      checked := checked + 1
      if X86Float.Fast.cvttRef (f := fmt) w a != IEEEFloat.Ref.toInt x86Policy fmt .towardZero true w a then
        failures := failures + 1
        IO.println s!"  FAIL cvttRef as Ref.toInt {w} {a.toNat}"
  -- Ref.roundWith against roundWith
  for t in [Tininess.beforeRounding, .afterRounding] do
    for rm in modes do
      for n in List.range 300 do
        for k in [-12, -9, -7, -5, -3, 0, 2] do
          for neg in [false, true] do
            checked := checked + 1
            let q : Rat := Value.signRat neg * ((n : Rat) / 1) * 2 ^ k
            if IEEEFloat.Ref.roundWith t fmt rm neg n 1 k != IEEEFloat.roundWith t fmt rm q then
              failures := failures + 1
              IO.println s!"  FAIL Ref.roundWith {n} {k}"
  if nanDiffers == 0 then
    failures := failures + 1
    IO.println "  FAIL: the alternative NaN rules never selected a different operand (quiet, signalling)"
  if underflowDiffers == 0 then
    failures := failures + 1
    IO.println "  FAIL: tininess before rounding never changed the underflow flag"
  IO.println s!"  policies: {checked} checked, {failures} failures ({nanDiffers} quiet/signalling operand pairs select differently, {underflowDiffers} underflow flags differ)"
  return (checked, failures)

end HardwareFloatTest.PolicyTest
