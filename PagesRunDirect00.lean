import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.DirectCheck
import SevenPlus.CostDirect0
import SevenPlus.CostDirect1
import SevenPlus.CostDirect2
import SevenPlus.CostDirect3
import SevenPlus.CostDirect4

namespace Seven.Direct


theorem checkedPagesRunDirect00 : Seven.ParallelPages.all [
    (fun _ => Seven.Tables.parallelLists cards0 check),
    (fun _ => Seven.Tables.parallelLists cards1 check),
    (fun _ => Seven.Tables.parallelLists cards2 check),
    (fun _ => Seven.Tables.parallelLists cards3 check),
    (fun _ => Seven.Tables.parallelLists cards4 check)] = true := by
  native_decide

theorem answers0 : cards0.all check = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.first checkedPagesRunDirect00
  exact pass

theorem answers1 : cards1.all check = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.second checkedPagesRunDirect00
  exact pass

theorem answers2 : cards2.all check = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.third checkedPagesRunDirect00
  exact pass

theorem answers3 : cards3.all check = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesRunDirect00
  exact pass

theorem answers4 : cards4.all check = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesRunDirect00
  exact pass

end Seven.Direct
