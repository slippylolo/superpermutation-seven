import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataW00

namespace Seven.Tables
open WholeGate

theorem paidW00 : DataW00.all whole = true := by
  apply checkedLists
  native_decide

end Seven.Tables
