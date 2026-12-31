import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP16

namespace Seven.Tables
open WholeGate

theorem paidP16 : DataP16.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
