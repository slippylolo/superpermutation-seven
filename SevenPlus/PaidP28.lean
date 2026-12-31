import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP28

namespace Seven.Tables
open WholeGate

theorem paidP28 : DataP28.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
