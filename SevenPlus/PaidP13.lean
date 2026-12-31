import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP13

namespace Seven.Tables
open WholeGate

theorem paidP13 : DataP13.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
