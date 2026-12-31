import FourCheck
namespace Seven.LowTri
open WholeGate LowLoss
abbrev Cases := List (Nat × Nat)
def allowed (skip : Cases) (fee cut rise cost count gas : Nat) :=
  LowFour.allowed fee cut rise cost count gas ||
    skip.contains (cost,5*cost+1-count)

def screenWith (skip : Cases) (choice : Code → Nat) (c : Code) :=
  let fee := c.unit-c.cap
  let cut := min (fee/5) (choice c)
  let rise := (fee-5*cut)/55
  decide (2*c.cap ≤ c.unit) ||
    Band.checkUpTo (LowFour.shifted c cut rise) 55 (allowed skip fee cut rise)

def choice (light plain : List Nat) (c : Code) :=
  let key := if c.score=0 then c.pieces else c.score
  if light.contains key then 2500 else if plain.contains key then 0 else 8000
end Seven.LowTri
