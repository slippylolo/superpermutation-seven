import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PairTest
import SevenPlus.DataP15
import SevenPlus.DataP16
import SevenPlus.DataP17
import SevenPlus.DataP18
import SevenPlus.DataP19

namespace Seven.Tables

open WholeGate
theorem checkedPagesJoinsP03 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataP15 joins),
    (fun _ => parallelLists DataP16 joins),
    (fun _ => parallelLists DataP17 joins),
    (fun _ => parallelLists DataP18 joins),
    (fun _ => parallelLists DataP19 joins)] = true := by
  native_decide

theorem joinsP15 : DataP15.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesJoinsP03
  exact pass

theorem joinsP16 : DataP16.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesJoinsP03
  exact pass

theorem joinsP17 : DataP17.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesJoinsP03
  exact pass

theorem joinsP18 : DataP18.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesJoinsP03
  exact pass

theorem joinsP19 : DataP19.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesJoinsP03
  exact pass

end Seven.Tables
