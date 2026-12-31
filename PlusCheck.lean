import NearSweep
import SevenPlus.PairIDs
namespace Seven.EndPlus
open WholeGate
def pass (_ : Slab.Bits) (c n q : Nat) := decide (c<14 ∨ 21*c+4 < 26+4*n ∨ q ≤ 1)
def screen (c : Code) (_ : Nat) := LowLoss.Near.checkUpTo c 59 pass
def highP (c : Code) :=
  let z := Pairs.decode c.score
  decide (Pairs.drift (Pairs.left z.a) < 25 ∨ Pairs.drift (Pairs.right z.b z.k) < 25) || screen c 0
end Seven.EndPlus
