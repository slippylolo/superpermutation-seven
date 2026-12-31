import SevenPlus.ParallelLists
import SixCap
import FiveTarget
import SpecialFive
import SevenPlus.WBounds
namespace Seven.Cost137.Fifth
open WholeGate
def accept (alts : List Code) (d : Code) :=
  !d.mixed || alts.any (Six.alike d) || fits true d

theorem accepted : alternatives.all (fits true) = true ∧
    Tables.tableW.all (accept alternatives) = true := by
  have both : Tables.parallelLists alternatives (fits true) = true ∧
      Tables.parallelLists Tables.tableW (accept alternatives) = true := by native_decide
  exact ⟨Tables.checkedLists _ _ both.1, Tables.checkedLists _ _ both.2⟩
end Seven.Cost137.Fifth
