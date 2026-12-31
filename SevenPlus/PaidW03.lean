import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataW03

namespace Seven.Tables
open WholeGate

theorem paidW03 : DataW03.all whole = true := by
  apply checkedLists
  native_decide

end Seven.Tables
