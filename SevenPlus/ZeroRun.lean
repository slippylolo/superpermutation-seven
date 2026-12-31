import SevenPlus.ParallelLists
import SevenPlus.ZeroData

namespace Seven.ZeroLoss
set_option maxHeartbeats 0 in
theorem checked : SmallLoss.zeroPatterns.all (fun p => valid (card data p)) = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.ZeroLoss
