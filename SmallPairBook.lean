import SevenPlus.ParallelLists
import SwapBook
namespace Seven.Cost137.SmallPair
open LowFour.Swap WholeGate
def margin (p : Code) := Few.roomK 2 p 1
def accept (p : Code) :=
  !p.mixed || decide (p.pieces ≠ 1 ∨ p.score ≠ 4) ||
    decide (2*(p.excess:Int) < margin p) ||
    (decide (0 < margin p) && pairs.all (ShortSwap.valid p))

theorem checked : Tables.tableW.all accept = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.Cost137.SmallPair
