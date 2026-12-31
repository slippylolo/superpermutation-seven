import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP03

namespace Seven.Tables
open WholeGate

theorem paidP03 : DataP03.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
