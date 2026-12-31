import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataP18

namespace Seven.Tables
open WholeGate

theorem paidP18 : DataP18.all economic = true := by
  apply checkedLists
  native_decide

end Seven.Tables
