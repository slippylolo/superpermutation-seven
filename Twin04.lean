import SevenPlus.ParallelLists
import Twin
import SevenPlus.DataW04

namespace Seven.PositiveBridge
theorem twin04 : Tables.DataW04.all twin = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
