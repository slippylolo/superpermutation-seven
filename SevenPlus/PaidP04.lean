import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP04

namespace Seven.Tables
open WholeGate

theorem paidP04 : DataP04.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
