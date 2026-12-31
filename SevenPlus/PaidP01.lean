import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP01

namespace Seven.Tables
open WholeGate

theorem paidP01 : DataP01.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
