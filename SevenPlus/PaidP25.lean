import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP25

namespace Seven.Tables
open WholeGate

theorem paidP25 : DataP25.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
