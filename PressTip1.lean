import SevenPlus.ParallelLists
import TipOwn
import SevenPlus.DataP04
import SevenPlus.DataP05
import SevenPlus.DataP06
import SevenPlus.DataP07

namespace Seven.PositiveBridge
open Tables
def tipSlice1 (_load : Unit := ()) := DataP04 ++ DataP05 ++ DataP06 ++ DataP07
theorem tipSlicePaid1 : tipSlice1.all tipGate = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
