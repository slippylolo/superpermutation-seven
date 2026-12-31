import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP30

namespace Seven.Tables
open WholeGate

theorem paidP30 : DataP30.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
