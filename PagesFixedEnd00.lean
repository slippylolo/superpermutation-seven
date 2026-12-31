import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.EndLift
import SevenPlus.EndCosts00
import SevenPlus.EndCosts01
import SevenPlus.EndCosts02
import SevenPlus.EndCosts03

namespace Seven.EndNames


theorem checkedPagesFixedEnd00 : Seven.ParallelPages.all [
    (fun _ => Seven.Tables.parallelLists EndCosts00 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts01 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts02 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts03 FlyEnd.priced)] = true := by
  native_decide

theorem paid00 : EndCosts00.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.first checkedPagesFixedEnd00
  exact pass

theorem paid01 : EndCosts01.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.second checkedPagesFixedEnd00
  exact pass

theorem paid02 : EndCosts02.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.third checkedPagesFixedEnd00
  exact pass

theorem paid03 : EndCosts03.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesFixedEnd00
  exact pass

end Seven.EndNames
