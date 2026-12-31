import SevenPlus.ParallelLists
import TipOwn
import SevenPlus.DataP08
import SevenPlus.DataP09
import SevenPlus.DataP10
import SevenPlus.DataP11

namespace Seven.PositiveBridge
open Tables
def tipSlice2 (_load : Unit := ()) := DataP08 ++ DataP09 ++ DataP10 ++ DataP11
theorem tipSlicePaid2 : tipSlice2.all tipGate = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
