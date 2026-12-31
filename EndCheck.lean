import NearSweep
import SevenPlus.PairIDs
namespace Seven.EndLoss
open WholeGate
def pass (_ : Slab.Bits) (c n q : Nat) := decide (21*c+4 < 26+4*n ∨ q ≤ 1)
def screen (c : Code) (_ : Nat) := LowLoss.Near.checkUpTo c 59 pass
def highP (c : Code) :=
  let z := Pairs.decode c.score
  decide (Pairs.drift (Pairs.left z.a) < 28 ∨ Pairs.drift (Pairs.right z.b z.k) < 28) || screen c 0
end Seven.EndLoss
