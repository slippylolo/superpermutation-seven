import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP08

namespace Seven.Tables
open WholeGate

theorem paidP08 : DataP08.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
