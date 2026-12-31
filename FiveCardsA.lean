import SevenPlus.ParallelLists
import FiveCheck
import SevenPlus.ABounds
namespace Seven.LowFive
theorem paidA : Tables.tableA.all screen = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.LowFive
