import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP11

namespace Seven.Tables
open WholeGate

theorem paidP11 : DataP11.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
