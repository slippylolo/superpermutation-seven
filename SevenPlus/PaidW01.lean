import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataW01

namespace Seven.Tables
open WholeGate

theorem paidW01 : DataW01.all whole = true := by
  apply checkedLists
  native_decide

end Seven.Tables
