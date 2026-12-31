import SevenPlus.ParallelLists
import Twin
import SevenPlus.DataW07

namespace Seven.PositiveBridge
theorem twin07 : Tables.DataW07.all twin = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
