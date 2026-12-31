import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataW06

namespace Seven.Tables
open WholeGate

theorem paidW06 : DataW06.all whole = true := by
  apply checkedLists
  native_decide

end Seven.Tables
