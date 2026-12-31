import SevenPlus.ParallelLists
import Twin
import SevenPlus.DataW05

namespace Seven.PositiveBridge
theorem twin05 : Tables.DataW05.all twin = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
