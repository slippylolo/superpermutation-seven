import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP05

namespace Seven.Tables
open WholeGate

theorem paidP05 : DataP05.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
