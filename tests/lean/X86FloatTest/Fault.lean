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
  /-- Perturb the native path (milestone 18): flip the lowest bit of a result
  that is not a NaN.  On a native operation these are exactly the results of
  the native branch, the host operation; NaN results come from the integer
  fallback and are kept.  Listed only for the harnesses of the native path. -/
  | native
deriving DecidableEq, Repr, Inhabited

def FaultKind.all : List FaultKind := [.swap, .ulp, .nanPayload, .flag, .zeroSign, .native]

def FaultKind.name : FaultKind → String
  | .none => "none" | .swap => "swap" | .ulp => "ulp" | .nanPayload => "nan"
  | .flag => "flag" | .zeroSign => "zerosign" | .native => "native"

def FaultKind.ofString? (s : String) : Option FaultKind :=
  (FaultKind.none :: FaultKind.all).find? (·.name == s)

/-- The variants other than `swap` on one predicted outcome `e` of an
operation with source kind `src`, result kind `dst` and operands `ops`.
Shared by `FaultKind.apply` and by harnesses whose model under test is not
an instruction model (`seqdiff`, and through `FaultKind.applyBits` the
literal and printing harnesses). -/
def FaultKind.applyExpect (k : FaultKind) (src dst : Kind) (ops : List UInt64) (e : Expect) :
    Expect :=
  match k with
  | .none | .swap => e
  | .ulp =>
    match RawFmt.ofKind dst, e.result with
    | some f, some r =>
      if !e.fault && f.isFiniteNonzero r then { e with result := some (r + 1) } else e
    | Option.none, some r =>
      -- integer results: off by one
      if !e.fault && dst != .rflags then { e with result := some (r + 1) } else e
    | _, _ => e
  | .nanPayload =>
    match RawFmt.ofKind dst, RawFmt.ofKind src, e.result with
    | some fd, some fs, some r =>
      if e.fault || !fd.isNaN r then e else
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
  | .flag => { e with flags := e.flags.map (· ^^^ 0x20) }
  | .native =>
    match RawFmt.ofKind dst, e.result with
    | some f, some r => if !e.fault && !f.isNaN r then { e with result := some (r ^^^ 1) } else e
    | _, _ => e
  | .zeroSign =>
    match RawFmt.ofKind dst, e.result with
    | some f, some r => if !e.fault && f.isZero r then { e with result := some (r ^^^ f.signBit) } else e
    | _, _ => e

/-- Apply a fault variant to a model. -/
def FaultKind.apply (k : FaultKind) (m : Model) : Model := fun op c =>
  match k with
  | .swap =>
    if op.arity ≥ 2 then m op { c with a := c.b, b := c.a } else m op c
  | _ => (m op c).map (k.applyExpect op.src op.dst ([c.a, c.b, c.c].take op.arity))

/-- Apply a fault variant (other than `swap`) to a single floating-point
result: bit pattern `r` of kind `k` (`.f32` or `.f64`) and flags `fl`
(MXCSR bit order, as in `Flags.toNat`).  For the literal-parsing and
printing harnesses, whose model under test returns one value. -/
def FaultKind.applyBits (f : FaultKind) (k : Kind) (r fl : Nat) : Nat × Nat :=
  let e := f.applyExpect k k [] { result := some r.toUInt64, flags := some fl.toUInt8 }
  ((e.result.getD 0).toNat, (e.flags.getD 0).toNat)

end X86FloatTest
