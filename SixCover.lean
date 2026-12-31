import SevenPlus.ParallelLists
import SixCap
import SpecialSix
import SevenPlus.WBounds
namespace Seven.Cost137.Six
open Special WholeGate

theorem accepted : alternatives.all fits = true ∧ Tables.tableW.all (accept alternatives) = true := by
  have both : Tables.parallelLists alternatives fits = true ∧
      Tables.parallelLists Tables.tableW (accept alternatives) = true := by native_decide
  exact ⟨Tables.checkedLists _ _ both.1, Tables.checkedLists _ _ both.2⟩

end Seven.Cost137.Six
