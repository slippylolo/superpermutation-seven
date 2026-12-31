import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PairTest
import SevenPlus.DataP25
import SevenPlus.DataP26
import SevenPlus.DataP27
import SevenPlus.DataP28
import SevenPlus.DataP29

namespace Seven.Tables

open WholeGate
theorem checkedPagesJoinsP05 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataP25 joins),
    (fun _ => parallelLists DataP26 joins),
    (fun _ => parallelLists DataP27 joins),
    (fun _ => parallelLists DataP28 joins),
    (fun _ => parallelLists DataP29 joins)] = true := by
  native_decide

theorem joinsP25 : DataP25.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesJoinsP05
  exact pass

theorem joinsP26 : DataP26.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesJoinsP05
  exact pass

theorem joinsP27 : DataP27.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesJoinsP05
  exact pass

theorem joinsP28 : DataP28.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesJoinsP05
  exact pass

theorem joinsP29 : DataP29.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesJoinsP05
  exact pass

end Seven.Tables
