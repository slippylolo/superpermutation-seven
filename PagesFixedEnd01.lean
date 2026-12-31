import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.EndLift
import SevenPlus.EndCosts04
import SevenPlus.EndCosts05
import SevenPlus.EndCosts06
import SevenPlus.EndCosts07

namespace Seven.EndNames


theorem checkedPagesFixedEnd01 : Seven.ParallelPages.all [
    (fun _ => Seven.Tables.parallelLists EndCosts04 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts05 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts06 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts07 FlyEnd.priced)] = true := by
  native_decide

theorem paid04 : EndCosts04.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.first checkedPagesFixedEnd01
  exact pass

theorem paid05 : EndCosts05.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.second checkedPagesFixedEnd01
  exact pass

theorem paid06 : EndCosts06.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.third checkedPagesFixedEnd01
  exact pass

theorem paid07 : EndCosts07.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesFixedEnd01
  exact pass

end Seven.EndNames
