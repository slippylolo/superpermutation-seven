import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP24

namespace Seven.Tables
open WholeGate

theorem paidP24 : DataP24.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
