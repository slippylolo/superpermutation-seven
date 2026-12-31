import SevenPlus.ParallelLists
import TipOwn
import SevenPlus.DataP12
import SevenPlus.DataP13
import SevenPlus.DataP14
import SevenPlus.DataP15

namespace Seven.PositiveBridge
open Tables
def tipSlice3 (_load : Unit := ()) := DataP12 ++ DataP13 ++ DataP14 ++ DataP15
theorem tipSlicePaid3 : tipSlice3.all tipGate = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
