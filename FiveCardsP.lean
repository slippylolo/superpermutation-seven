import SevenPlus.ParallelLists
import FiveCheck
import SevenPlus.PBounds
namespace Seven.LowFive
theorem paidP : Tables.tableP.all screen = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.LowFive
