import SevenPlus.ParallelLists
import Twin
import SevenPlus.DataW02

namespace Seven.PositiveBridge
theorem twin02 : Tables.DataW02.all twin = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
