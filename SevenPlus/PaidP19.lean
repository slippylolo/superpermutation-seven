import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP19

namespace Seven.Tables
open WholeGate

theorem paidP19 : DataP19.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
