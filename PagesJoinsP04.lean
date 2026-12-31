import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PairTest
import SevenPlus.DataP20
import SevenPlus.DataP21
import SevenPlus.DataP22
import SevenPlus.DataP23
import SevenPlus.DataP24

namespace Seven.Tables

open WholeGate
theorem checkedPagesJoinsP04 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataP20 joins),
    (fun _ => parallelLists DataP21 joins),
    (fun _ => parallelLists DataP22 joins),
    (fun _ => parallelLists DataP23 joins),
    (fun _ => parallelLists DataP24 joins)] = true := by
  native_decide

theorem joinsP20 : DataP20.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesJoinsP04
  exact pass

theorem joinsP21 : DataP21.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesJoinsP04
  exact pass

theorem joinsP22 : DataP22.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesJoinsP04
  exact pass

theorem joinsP23 : DataP23.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesJoinsP04
  exact pass

theorem joinsP24 : DataP24.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesJoinsP04
  exact pass

end Seven.Tables
