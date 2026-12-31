import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP17

namespace Seven.Tables
open WholeGate

theorem paidP17 : DataP17.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
