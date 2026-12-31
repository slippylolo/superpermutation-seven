import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataW04

namespace Seven.Tables
open WholeGate

theorem paidW04 : DataW04.all whole = true := by
  apply checkedLists
  native_decide

end Seven.Tables
