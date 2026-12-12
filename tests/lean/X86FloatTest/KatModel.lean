import X86FloatTest.Model
import X86Float.Spec.Ops

/-!
# Known-answer model (test only)

A small table of hardware cases whose outcomes are worked out by hand from
the Intel SDM (Vol. 1 §4.8.3.5 and Table 4-7 for NaN propagation, Vol. 1
§11.5 for the SSE exceptions, and the instruction pages for `min`/`max`,
`comis*`/`ucomis*` and the conversions).  Each entry gives the full outcome:
result bits including NaN payloads, all six sticky flags, and for unmasked
exceptions the fault outcome (destination unwritten, flags at the fault).

It exists so that the fault-injection matrix can exercise the NaN-payload
and flag variants before the library's own models exist.  Asymmetric cases
appear in both operand orders, so that the swapped-operand variant looks up
the other entry and predicts a different outcome.

The table is parametrised by the CPU vendor (`X86Float.Vendor`): the single
known vendor difference, the invalid flag of FMA `0 × ∞ + qNaN` (raised per
the Intel SDM, not raised on AMD Zen 4), has a case that follows it.
-/
namespace X86FloatTest

structure Kat where
  op : String
  mxcsr : UInt32
  a : UInt64
  b : UInt64
  c : UInt64 := 0
  expect : Expect

/-- The prior destination contents the corpus uses for unary ops. -/
def katPrior64 : UInt64 := 0x5555555555555555
def katPrior32 : UInt64 := 0x55555555

private def dflt : UInt32 := 0x1F80
private def unmaskIE : UInt32 := 0x1F00
private def ftz : UInt32 := 0x9F80
private def ftzUnmaskUE : UInt32 := 0x9780

private def ok (r : UInt64) (fl : UInt8) : Expect := { result := some r, flags := some fl }
private def trap (d : UInt64) (fl : UInt8) : Expect :=
  { result := some d, flags := some fl, fault := true }

-- binary64 constants
private def d1 : UInt64 := 0x3FF0000000000000     -- 1.0
private def d2 : UInt64 := 0x4000000000000000     -- 2.0
private def d3 : UInt64 := 0x4008000000000000     -- 3.0
private def qA : UInt64 := 0x7FF8000000000001     -- quiet NaN, payload 1
private def qB : UInt64 := 0x7FF8000000000002     -- quiet NaN, payload 2
private def sA : UInt64 := 0x7FF0000000000001     -- signalling NaN, payload 1
private def sNeg : UInt64 := 0xFFF0000000000003   -- negative signalling NaN
private def indef64 : UInt64 := 0xFFF8000000000000 -- default NaN (QNaN floating indefinite)
-- binary32 constants
private def f1 : UInt64 := 0x3F800000             -- 1.0f
private def fsA : UInt64 := 0x7F800001            -- signalling NaN, payload 1

/-- Flags: IE = 0x01, ZE = 0x04, OE = 0x08, PE = 0x20. -/
def katTable (v : X86Float.Vendor) : List Kat := [
  -- default environment
  ⟨"subsd", dflt, d3, d1, 0, ok d2 0⟩,
  ⟨"subsd", dflt, d1, d3, 0, ok 0xC000000000000000 0⟩,
  -- two QNaNs: the first source is returned
  ⟨"addsd", dflt, qA, qB, 0, ok qA 0⟩,
  ⟨"addsd", dflt, qB, qA, 0, ok qB 0⟩,
  -- an SNaN source is quieted, keeping sign and payload; invalid
  ⟨"addsd", dflt, sA, d1, 0, ok 0x7FF8000000000001 0x01⟩,
  ⟨"mulsd", dflt, d1, sNeg, 0, ok 0xFFF8000000000003 0x01⟩,
  -- 1 + 2^-60 rounds to 1: inexact
  ⟨"addsd", dflt, d1, 0x3C30000000000000, 0, ok d1 0x20⟩,
  ⟨"divsd", dflt, d1, 0, 0, ok 0x7FF0000000000000 0x04⟩,
  ⟨"divsd", dflt, 0, 0, 0, ok indef64 0x01⟩,
  -- zero signs: -0 + -0 = -0, 1 - 1 = +0 (round to nearest)
  ⟨"addsd", dflt, 0x8000000000000000, 0x8000000000000000, 0, ok 0x8000000000000000 0⟩,
  ⟨"subsd", dflt, d1, d1, 0, ok 0 0⟩,
  -- max finite * 2 overflows: overflow and inexact
  ⟨"mulsd", dflt, 0x7FEFFFFFFFFFFFFF, d2, 0, ok 0x7FF0000000000000 0x28⟩,
  -- one QNaN source: it is returned
  ⟨"addss", dflt, f1, 0x7FC00123, 0, ok 0x7FC00123 0⟩,
  -- min/max: a NaN in either source returns the second source, with
  -- invalid even for QNaNs; an SNaN second source is returned unchanged
  ⟨"minsd", dflt, qA, d1, 0, ok d1 0x01⟩,
  ⟨"minsd", dflt, d1, qA, 0, ok qA 0x01⟩,
  ⟨"minss", dflt, fsA, f1, 0, ok f1 0x01⟩,
  ⟨"minss", dflt, f1, fsA, 0, ok fsA 0x01⟩,
  ⟨"sqrtsd", dflt, 0xBFF0000000000000, katPrior64, 0, ok indef64 0x01⟩,
  -- conversions keep the most significant payload bits
  ⟨"cvtsd2ss", dflt, 0x7FF8000020000000, katPrior32, 0, ok 0x7FC00001 0⟩,
  ⟨"cvtss2sd", dflt, fsA, katPrior64, 0, ok 0x7FF8000020000000 0x01⟩,
  -- comparisons: RFLAGS ZF=0x40 PF=0x04 CF=0x01
  ⟨"comisd", dflt, d1, d2, 0, ok 0x01 0⟩,
  ⟨"comisd", dflt, d2, d1, 0, ok 0x00 0⟩,
  ⟨"ucomisd", dflt, qA, d1, 0, ok 0x45 0⟩,
  ⟨"comisd", dflt, qA, d1, 0, ok 0x45 0x01⟩,
  -- float -> integer: NaN gives the integer indefinite; 2.5 truncates to 2
  ⟨"cvttsd2si32", dflt, qA, 0x1234, 0, ok 0x80000000 0x01⟩,
  ⟨"cvttsd2si64", dflt, 0x4004000000000000, 0x1234, 0, ok 2 0x20⟩,
  -- FMA3 (skipped on CPUs without it): vfmadd213sd computes b·a + c.
  -- 0 × ∞ + qNaN returns the qNaN; invalid only where the vendor raises it.
  ⟨"vfmadd213sd", dflt, 0, 0x7FF0000000000000, 0x7FF8000000000005,
    ok 0x7FF8000000000005 (if v.fmaZeroInfQNaNInvalid then 0x01 else 0)⟩,
  ⟨"vfmadd213sd", dflt, d2, d3, d1, ok 0x401C000000000000 0⟩,
  -- invalid unmasked: the trap is taken and the destination is not written
  -- (RFLAGS keeps the stub's preloaded 0x8D5; xmm0 keeps the first source;
  -- rax keeps its preloaded value)
  ⟨"comisd", unmaskIE, qA, d1, 0, trap rflagsPreload 0x01⟩,
  ⟨"ucomiss", unmaskIE, fsA, f1, 0, trap rflagsPreload 0x01⟩,
  ⟨"addsd", unmaskIE, sA, d1, 0, trap sA 0x01⟩,
  ⟨"cvttsd2si32", unmaskIE, qA, 0x1234, 0, trap 0x1234 0x01⟩,
  -- no exception, so no trap
  ⟨"addsd", unmaskIE, d1, d2, 0, ok d3 0⟩,
  ⟨"ucomisd", unmaskIE, qA, d1, 0, ok 0x45 0⟩,
  -- FTZ (Vol. 1 §10.2.3.3): a tiny result is flushed to zero with UE PE
  -- (here 2^-1022 × 0.5 = 2^-1023, exact); with underflow unmasked FTZ has
  -- no effect and the tiny result traps with UE only, the destination
  -- unwritten (xmm0 keeps the first source)
  ⟨"mulsd", ftz, 0x0010000000000000, 0x3FE0000000000000, 0, ok 0 0x30⟩,
  ⟨"mulsd", ftz, 0x3FE0000000000000, 0x0010000000000000, 0, ok 0 0x30⟩,
  ⟨"mulsd", ftzUnmaskUE, 0x0010000000000000, 0x3FE0000000000000, 0,
    trap 0x0010000000000000 0x10⟩,
  ⟨"mulsd", ftzUnmaskUE, 0x3FE0000000000000, 0x0010000000000000, 0,
    trap 0x3FE0000000000000 0x10⟩,
  -- 2^-126 × (1 − 2^-24) = 2^-126 − 2^-150, the midpoint between the largest
  -- subnormal and 2^-126: it rounds to 2^-126, but the unbounded-exponent
  -- result 2^-126 − 2^-150 is tiny, so UE PE; under FTZ the result is +0
  ⟨"mulss", dflt, 0x00800000, 0x3F7FFFFF, 0, ok 0x00800000 0x30⟩,
  ⟨"mulss", dflt, 0x3F7FFFFF, 0x00800000, 0, ok 0x00800000 0x30⟩,
  ⟨"mulss", ftz, 0x00800000, 0x3F7FFFFF, 0, ok 0 0x30⟩,
  ⟨"mulss", ftz, 0x3F7FFFFF, 0x00800000, 0, ok 0 0x30⟩
]

def katModel (v : X86Float.Vendor) : ModelEntry where
  model := fun op c =>
    ((katTable v).find? fun k =>
      k.op == op.name && k.mxcsr == c.mxcsr && k.a == c.a && k.b == c.b && k.c == c.c).map
      (·.expect)
  extraCmds := fun op mx =>
    (((katTable v).filter fun k => k.op == op.name && k.mxcsr == mx).map
      fun k => (⟨k.op, k.mxcsr, k.a, k.b, k.c⟩ : HwCmd)).toArray

end X86FloatTest
