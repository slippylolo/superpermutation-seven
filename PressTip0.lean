import SevenPlus.ParallelLists
import TipOwn
import SevenPlus.DataP00
import SevenPlus.DataP01
import SevenPlus.DataP02
import SevenPlus.DataP03

namespace Seven.PositiveBridge
open Tables
def tipSlice0 (_load : Unit := ()) := DataP00 ++ DataP01 ++ DataP02 ++ DataP03
theorem tipSlicePaid0 : tipSlice0.all tipGate = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
