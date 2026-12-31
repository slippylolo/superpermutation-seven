import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP07

namespace Seven.Tables
open WholeGate

theorem paidP07 : DataP07.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
