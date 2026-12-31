import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataW05

namespace Seven.Tables
open WholeGate

theorem paidW05 : DataW05.all whole = true := by
  apply checkedLists
  native_decide

end Seven.Tables
