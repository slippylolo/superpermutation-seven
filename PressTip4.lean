import SevenPlus.ParallelLists
import TipOwn
import SevenPlus.DataP16
import SevenPlus.DataP17
import SevenPlus.DataP18
import SevenPlus.DataP19

namespace Seven.PositiveBridge
open Tables
def tipSlice4 (_load : Unit := ()) := DataP16 ++ DataP17 ++ DataP18 ++ DataP19
theorem tipSlicePaid4 : tipSlice4.all tipGate = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
