import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP06

namespace Seven.Tables
open WholeGate

theorem paidP06 : DataP06.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
