/-! SplitMix64: a small, replayable PRNG for tests. -/
namespace HardwareFloatTest

structure Rng where
  state : UInt64
deriving Repr

namespace Rng

def ofSeed (seed : UInt64) : Rng := ⟨seed⟩

def next (g : Rng) : UInt64 × Rng :=
  let s := g.state + 0x9E3779B97F4A7C15
  let z := s
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-- A value in `[0, n)` (slightly biased, fine for tests). -/
def below (g : Rng) (n : Nat) : Nat × Rng :=
  let (x, g) := g.next
  (if n = 0 then 0 else x.toNat % n, g)

/-- Derive an independent seed from a seed and a label. -/
def deriveSeed (seed : UInt64) (label : String) : UInt64 :=
  label.foldl (fun h c => (h ^^^ c.toNat.toUInt64) * 0x100000001B3) (seed ^^^ 0xCBF29CE484222325)

end Rng
end HardwareFloatTest
