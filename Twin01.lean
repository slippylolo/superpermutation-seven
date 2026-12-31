import SevenPlus.ParallelLists
import Twin
import SevenPlus.DataW01

namespace Seven.PositiveBridge
theorem twin01 : Tables.DataW01.all twin = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
