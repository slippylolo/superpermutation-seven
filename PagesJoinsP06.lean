import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PairTest
import SevenPlus.DataP30
import SevenPlus.DataP31
import SevenPlus.DataP32
import SevenPlus.DataP33
import SevenPlus.DataP34

namespace Seven.Tables

open WholeGate
theorem checkedPagesJoinsP06 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataP30 joins),
    (fun _ => parallelLists DataP31 joins),
    (fun _ => parallelLists DataP32 joins),
    (fun _ => parallelLists DataP33 joins),
    (fun _ => parallelLists DataP34 joins)] = true := by
  native_decide

theorem joinsP30 : DataP30.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesJoinsP06
  exact pass

theorem joinsP31 : DataP31.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesJoinsP06
  exact pass

theorem joinsP32 : DataP32.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesJoinsP06
  exact pass

theorem joinsP33 : DataP33.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesJoinsP06
  exact pass

theorem joinsP34 : DataP34.all joins = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesJoinsP06
  exact pass

end Seven.Tables
