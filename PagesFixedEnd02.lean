import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.EndLift
import SevenPlus.EndCosts08
import SevenPlus.EndCosts09
import SevenPlus.EndCosts10
import SevenPlus.EndCosts11

namespace Seven.EndNames


theorem checkedPagesFixedEnd02 : Seven.ParallelPages.all [
    (fun _ => Seven.Tables.parallelLists EndCosts08 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts09 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts10 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts11 FlyEnd.priced)] = true := by
  native_decide

theorem paid08 : EndCosts08.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.first checkedPagesFixedEnd02
  exact pass

theorem paid09 : EndCosts09.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.second checkedPagesFixedEnd02
  exact pass

theorem paid10 : EndCosts10.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.third checkedPagesFixedEnd02
  exact pass

theorem paid11 : EndCosts11.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesFixedEnd02
  exact pass

end Seven.EndNames
