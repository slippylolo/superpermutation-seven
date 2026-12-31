import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataW02

namespace Seven.Tables
open WholeGate

theorem paidW02 : DataW02.all whole = true := by
  apply checkedLists
  native_decide

end Seven.Tables
