import X86FloatTest.Model

/-!
# Fault injection

Each harness is run against deliberately broken variants of the model
under test and must report a failure for each of them.  A variant wraps
a model; it does not edit the library.
-/
namespace X86FloatTest

inductive FaultKind where
  | none
  /-- Swap the first two operands. -/
  | swap
  /-- Move a finite nonzero result one ulp (add one to the bit pattern). -/
  | ulp
  /-- Choose the wrong NaN payload: return another NaN operand's quieted
  payload, or else flip a payload bit.  The sign and quiet bit of the
  result are kept and it stays a NaN, so only the payload is wrong. -/
  | nanPayload
  /-- Flip the precision (inexact) flag; if precision cannot be checked,
  flip invalid. -/
  | flag
  /-- Flip the sign of a zero result. -/
  | zeroSign
deriving DecidableEq, Repr, Inhabited

def FaultKind.all : List FaultKind := [.swap, .ulp, .nanPayload, .flag, .zeroSign]

def FaultKind.name : FaultKind → String
  | .none => "none" | .swap => "swap" | .ulp => "ulp" | .nanPayload => "nan"
  | .flag => "flag" | .zeroSign => "zerosign"

def FaultKind.ofString? (s : String) : Option FaultKind :=
  (FaultKind.none :: FaultKind.all).find? (·.name == s)

/-- Apply a fault variant to a model. -/
def FaultKind.apply (k : FaultKind) (m : Model) : Model := fun op c =>
  match k with
  | FaultKind.none => m op c
  | .swap =>
    if op.arity ≥ 2 then m op { c with a := c.b, b := c.a } else m op c
  | .ulp => (m op c).map fun e =>
    match RawFmt.ofKind op.dst, e.result with
    | some f, some r =>
      if !e.fault && f.isFiniteNonzero r then { e with result := some (r + 1) } else e
    | Option.none, some r =>
      -- integer results: off by one
      if !e.fault && op.dst != .rflags then { e with result := some (r + 1) } else e
    | _, _ => e
  | .nanPayload => (m op c).map fun e =>
    match RawFmt.ofKind op.dst, RawFmt.ofKind op.src, e.result with
    | some fd, some fs, some r =>
      if e.fault || !fd.isNaN r then e else
      let ops := [c.a, c.b, c.c].take op.arity
      let keep := fd.signBit ||| fd.quietBit
      -- another NaN operand of the same format, quieted, whose sign and
      -- quiet bit match the result but whose payload differs
      let alt := if fd.width == fs.width then
          ops.map (· ||| fs.quietBit) |>.find? fun x =>
            fs.isNaN x && x != r && (x &&& keep) == (r &&& keep)
        else Option.none
      -- else flip the lowest payload bit, or the next one if flipping the
      -- lowest would turn a signalling NaN into an infinity
      let flipped := if fd.isNaN (r ^^^ 1) then r ^^^ 1 else r ^^^ 2
      { e with result := some (alt.getD flipped) }
    | _, _, _ => e
  | .flag => (m op c).map fun e =>
    { e with flags := e.flags.map (· ^^^ 0x20) }
  | .zeroSign => (m op c).map fun e =>
    match RawFmt.ofKind op.dst, e.result with
    | some f, some r => if !e.fault && f.isZero r then { e with result := some (r ^^^ f.signBit) } else e
    | _, _ => e

end X86FloatTest
