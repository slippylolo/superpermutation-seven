import SevenPlus.ParallelLists
import HighCheck
import SevenPlus.ABounds
import SevenPlus.PBounds
namespace Seven.LowHigh
theorem paidP : Tables.tableP.all highP = true := by
  apply Seven.Tables.checkedLists
  native_decide
theorem paidPath : Tables.allPaths.all (fun c => decide (0 < allowance c.pieces) || screen c 0) = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.LowHigh
