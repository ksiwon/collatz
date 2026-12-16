import Std

/-! An exact finite obstruction to bounding the reciprocal sum on every fixed
34-odd-step segment above the verification floor. Each integer contribution
rounds 1000*M/x down, so their sum gives a lower bound on the real sum. -/

namespace Collatz.ShortBlock

def floorValue : Nat := 2^71

def exponents : List Nat :=
  [1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1]

/-- Validate the exact Syracuse step, the floor and oddness at both endpoints,
and return the sum of rounded-down reciprocal terms for the source vertices. -/
def validate (x : Nat) (word : List Nat) : Option Nat :=
  if floorValue ≤ x ∧ x < 2 * floorValue ∧ x % 2 = 1 then
    match word with
    | [] => some 0
    | a :: rest =>
      let y := (3*x+1) / 2^a
      if 3*x+1 = 2^a*y then
        (validate y rest).map (fun tail => 1000*floorValue/x + tail)
      else none
  else none

theorem reciprocal_obstruction :
    exponents.length = 34 ∧
    validate (floorValue + 352581544991739) exponents = some 24929 ∧
    700 * exponents.length < 24929 := by decide

#print axioms reciprocal_obstruction

end Collatz.ShortBlock
