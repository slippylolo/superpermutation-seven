import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataW08

namespace Seven.Tables
open WholeGate

theorem paidW08 : DataW08.all whole = true := by
  apply checkedLists
  native_decide

end Seven.Tables
