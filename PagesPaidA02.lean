import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataA09
import SevenPlus.DataA10
import SevenPlus.DataA11
import SevenPlus.DataA12
import SevenPlus.DataA13

namespace Seven.Tables

open WholeGate
theorem checkedPagesPaidA02 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataA09 economic),
    (fun _ => parallelLists DataA10 economic),
    (fun _ => parallelLists DataA11 economic),
    (fun _ => parallelLists DataA12 economic),
    (fun _ => parallelLists DataA13 economic)] = true := by
  native_decide

theorem paidA09 : DataA09.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesPaidA02
  exact pass

theorem paidA10 : DataA10.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesPaidA02
  exact pass

theorem paidA11 : DataA11.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesPaidA02
  exact pass

theorem paidA12 : DataA12.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesPaidA02
  exact pass

theorem paidA13 : DataA13.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesPaidA02
  exact pass

end Seven.Tables
