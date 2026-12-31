import SevenPlus.ParallelLists
import FourSwap
import SevenPlus.ABounds
import SevenPlus.PBounds
namespace Seven.LowFour.Swap
theorem paidP : Tables.tableP.all screen = true := by
  apply Seven.Tables.checkedLists
  native_decide
theorem paidAT : Tables.allPaths.all screen = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.LowFour.Swap
