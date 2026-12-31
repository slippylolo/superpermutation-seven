import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP14

namespace Seven.Tables
open WholeGate

theorem paidP14 : DataP14.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
