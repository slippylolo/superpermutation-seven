import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP20

namespace Seven.Tables
open WholeGate

theorem paidP20 : DataP20.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
