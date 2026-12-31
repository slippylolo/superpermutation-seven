import SevenPlus.ParallelLists
import Twin
import SevenPlus.DataW03

namespace Seven.PositiveBridge
theorem twin03 : Tables.DataW03.all twin = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
