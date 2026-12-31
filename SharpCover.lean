import SevenPlus.ParallelLists
import LastWide
import SixCap
import SharpCap
import SpecialCharge
import SpecialFew
import SpecialFive
import SpecialFour
import SevenPlus.WBounds
namespace Seven.Cost137.Few.RichCard
open WholeGate
def deck := last ++ addenda ++ alternatives ++ Fourth.alternatives ++ Fifth.alternatives

def accept (k : Nat) (d : Code) :=
  !d.mixed || fits k d || deck.any (fun p => Six.alike d p && fits k p)

theorem accepted : Tables.tableW.all (accept 2) = true ∧
    Tables.tableW.all (accept 3) = true := by
  have both : Tables.parallelLists Tables.tableW (accept 2) = true ∧
      Tables.parallelLists Tables.tableW (accept 3) = true := by native_decide
  exact ⟨Tables.checkedLists _ _ both.1, Tables.checkedLists _ _ both.2⟩

theorem paidDeck : deck.all Sprint.payable = true := by
  simp only [deck,List.all_append,lastPaid,settled,paid,Fourth.paid,Fifth.paid,Bool.true_and]
end Seven.Cost137.Few.RichCard
