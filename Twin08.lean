import SevenPlus.ParallelLists
import Twin
import SevenPlus.DataW08

namespace Seven.PositiveBridge
theorem twin08 : Tables.DataW08.all twin = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
