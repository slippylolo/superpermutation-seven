import SevenPlus.ParallelLists
import Twin
import SevenPlus.DataW06

namespace Seven.PositiveBridge
theorem twin06 : Tables.DataW06.all twin = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
