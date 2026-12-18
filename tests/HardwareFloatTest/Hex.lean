/-! Hex formatting and parsing for test output. -/
namespace HardwareFloatTest

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Lower-case hex, no prefix, at least `width` digits. -/
def toHex (n : Nat) (width : Nat := 1) : String := Id.run do
  let mut ds : List Char := []
  let mut m := n
  while m > 0 do
    ds := hexDigit (m % 16) :: ds
    m := m / 16
  let s := String.ofList ds
  return String.ofList (List.replicate (width - s.length) '0') ++ s

def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def ofHex? (s : String) : Option Nat :=
  let s := if s.startsWith "0x" then s.drop 2 else s
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind fun a => (hexVal? c).map (a * 16 + ·)) (some 0)

end HardwareFloatTest
