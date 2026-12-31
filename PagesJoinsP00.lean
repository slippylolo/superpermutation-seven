import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PairTest
import SevenPlus.DataP00
import SevenPlus.DataP01
import SevenPlus.DataP02
import SevenPlus.DataP03
import SevenPlus.DataP04

namespace Seven.Tables

open WholeGate
theorem checkedPagesJoinsP00 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataP00 joins),
    (fun _ => parallelLists DataP01 joins),
    (fun _ => parallelLists DataP02 joins),
    (fun _ => parallelLists DataP03 joins),
    (fun _ => parallelLists DataP04 joins)] = true := by
  native_decide

theorem joinsP00 : DataP00.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesJoinsP00
  exact pass

theorem joinsP01 : DataP01.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesJoinsP00
  exact pass

theorem joinsP02 : DataP02.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesJoinsP00
  exact pass

theorem joinsP03 : DataP03.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesJoinsP00
  exact pass

theorem joinsP04 : DataP04.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesJoinsP00
  exact pass

end Seven.Tables
