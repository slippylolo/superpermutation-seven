import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PairTest
import SevenPlus.DataP05
import SevenPlus.DataP06
import SevenPlus.DataP07
import SevenPlus.DataP08
import SevenPlus.DataP09

namespace Seven.Tables

open WholeGate
theorem checkedPagesJoinsP01 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataP05 joins),
    (fun _ => parallelLists DataP06 joins),
    (fun _ => parallelLists DataP07 joins),
    (fun _ => parallelLists DataP08 joins),
    (fun _ => parallelLists DataP09 joins)] = true := by
  native_decide

theorem joinsP05 : DataP05.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesJoinsP01
  exact pass

theorem joinsP06 : DataP06.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesJoinsP01
  exact pass

theorem joinsP07 : DataP07.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesJoinsP01
  exact pass

theorem joinsP08 : DataP08.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesJoinsP01
  exact pass

theorem joinsP09 : DataP09.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesJoinsP01
  exact pass

end Seven.Tables
