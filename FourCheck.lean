import BandSweep
namespace Seven.LowFour
open WholeGate LowLoss
def allowed (fee cut rise cost count gas : Nat) :=
  decide (cost < 4 ∨ 5*cost+1 < count ∨ (cost < 14 ∧ 5*cost+1 < count+5) ∨
    gas + cut*count + rise*(cost-1) ≤ 1+fee+cut*(5*(cost-1)+1))

def trim (cut x : Nat) := if x = 0 then 0 else max 1 (x-cut)
def shifted (c : Code) (cut rise : Nat) :=
  { c with unit := c.unit - 5*cut + rise, numbers := c.numbers.map (trim cut) }

def lower : List Nat :=
  [1808,2342,2860,3482,3745,4794,4818,4978,5709,5820,5886,10166,10431,10616,
    11167,11415,11456,12429,12479,12493,12553,12835,13250,13473,13572,13621,13727,13950,
    14121,14131,14272,14568,14754,14766,14840,14915,15001,15002,15010,15188,15307,15635]
def choice (c : Code) := if lower.contains c.pieces then 5000 else 8000

def screen (c : Code) :=
  let fee := 2*(c.unit-c.cap)
  let cut := min (fee/5) (choice c)
  let rise := (fee-5*cut)/51
  decide (3*c.cap ≤ 2*c.unit) ||
    Band.checkUpTo (shifted c cut rise) 51 (allowed fee cut rise)
end Seven.LowFour
