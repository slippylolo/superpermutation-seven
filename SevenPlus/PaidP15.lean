import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP15

namespace Seven.Tables
open WholeGate

theorem paidP15 : DataP15.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
