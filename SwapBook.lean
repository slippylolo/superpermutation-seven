import SevenPlus.ParallelLists
import FourSwap
import FewTarget
import SevenPlus.WBounds
namespace Seven.Cost137.ShortSwap
open LowFour.Swap WholeGate
def budget (m x : Nat) : Int :=
  if m=2 then (x:Int)-3 else if x=4 then 5 else x

def valid (p : Code) (r : Pair) :=
  let ids := r.lhs ++ r.rhs
  let gross := pay p ids
  contact p ids || ids.all fun i => decide (gross ≤ 2*p.unit+p.p i)

def margin (p : Code) := Few.roomK 3 p (budget p.pieces p.score)
def accept (p : Code) :=
  !p.mixed || decide (p.pieces=1 ∧ p.score>4) ||
    decide (2*(p.excess:Int) < margin p) ||
    (decide (0 < margin p) && pairs.all (valid p))

theorem checked : Tables.tableW.all accept = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.Cost137.ShortSwap
