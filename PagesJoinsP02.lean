import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PairTest
import SevenPlus.DataP10
import SevenPlus.DataP11
import SevenPlus.DataP12
import SevenPlus.DataP13
import SevenPlus.DataP14

namespace Seven.Tables

open WholeGate
theorem checkedPagesJoinsP02 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataP10 joins),
    (fun _ => parallelLists DataP11 joins),
    (fun _ => parallelLists DataP12 joins),
    (fun _ => parallelLists DataP13 joins),
    (fun _ => parallelLists DataP14 joins)] = true := by
  native_decide

theorem joinsP10 : DataP10.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesJoinsP02
  exact pass

theorem joinsP11 : DataP11.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesJoinsP02
  exact pass

theorem joinsP12 : DataP12.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesJoinsP02
  exact pass

theorem joinsP13 : DataP13.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesJoinsP02
  exact pass

theorem joinsP14 : DataP14.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesJoinsP02
  exact pass

end Seven.Tables
