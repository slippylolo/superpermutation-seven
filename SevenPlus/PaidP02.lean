import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP02

namespace Seven.Tables
open WholeGate

theorem paidP02 : DataP02.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
