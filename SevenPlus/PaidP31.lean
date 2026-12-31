import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP31

namespace Seven.Tables
open WholeGate

theorem paidP31 : DataP31.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
