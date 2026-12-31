import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataW07

namespace Seven.Tables
open WholeGate

theorem paidW07 : DataW07.all whole = true := by
  apply checkedLists
  native_decide

end Seven.Tables
