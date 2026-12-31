import BandSweep
namespace Seven.LowFive
open WholeGate LowLoss

def allowed (fee rise cost count gas : Nat) :=
  decide (5*cost+1 < count ∨ (cost < 7 ∧ 5*cost+1 < count+5) ∨
    gas + rise*(cost-1) ≤ 1+fee)

def raised (c : Code) (rise : Nat) := {c with unit := c.unit + rise}

def screen (c : Code) :=
  let fee := 3*(c.unit-c.cap)
  let rise := fee/47
  decide (4*c.cap ≤ 3*c.unit) ||
    Band.checkUpTo (raised c rise) 47 (allowed fee rise)
end Seven.LowFive
