import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP21

namespace Seven.Tables
open WholeGate

theorem paidP21 : DataP21.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
