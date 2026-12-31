import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.EndLift
import SevenPlus.EndCosts12
import SevenPlus.EndCosts13
import SevenPlus.EndCosts14
import SevenPlus.EndCosts15

namespace Seven.EndNames


theorem checkedPagesFixedEnd03 : Seven.ParallelPages.all [
    (fun _ => Seven.Tables.parallelLists EndCosts12 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts13 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts14 FlyEnd.priced),
    (fun _ => Seven.Tables.parallelLists EndCosts15 FlyEnd.priced)] = true := by
  native_decide

theorem paid12 : EndCosts12.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.first checkedPagesFixedEnd03
  exact pass

theorem paid13 : EndCosts13.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.second checkedPagesFixedEnd03
  exact pass

theorem paid14 : EndCosts14.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.third checkedPagesFixedEnd03
  exact pass

theorem paid15 : EndCosts15.all FlyEnd.priced = true := by
  apply Seven.Tables.checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesFixedEnd03
  exact pass

end Seven.EndNames
