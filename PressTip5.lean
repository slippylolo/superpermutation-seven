import SevenPlus.ParallelLists
import TipOwn
import SevenPlus.DataP20
import SevenPlus.DataP21
import SevenPlus.DataP22
import SevenPlus.DataP23
import SevenPlus.DataP24
import SevenPlus.DataP25
import SevenPlus.DataP26
import SevenPlus.DataP27
import SevenPlus.DataP28
import SevenPlus.DataP29
import SevenPlus.DataP30
import SevenPlus.DataP31
import SevenPlus.DataP32
import SevenPlus.DataP33
import SevenPlus.DataP34

namespace Seven.PositiveBridge
open Tables
def tipSlice5 (_load : Unit := ()) := DataP20 ++ DataP21 ++ DataP22 ++ DataP23 ++ DataP24 ++ DataP25 ++ DataP26 ++ DataP27 ++ DataP28 ++ DataP29 ++ DataP30 ++ DataP31 ++ DataP32 ++ DataP33 ++ DataP34
theorem tipSlicePaid5 : tipSlice5.all tipGate = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.PositiveBridge
