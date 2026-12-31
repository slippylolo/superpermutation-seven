import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataA00
import SevenPlus.DataA01
import SevenPlus.DataA02
import SevenPlus.DataA03

namespace Seven.Tables

open WholeGate
theorem checkedPagesPaidA00 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataA00 economic),
    (fun _ => parallelLists DataA01 economic),
    (fun _ => parallelLists DataA02 economic),
    (fun _ => parallelLists DataA03 economic)] = true := by
  native_decide

theorem paidA00 : DataA00.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesPaidA00
  exact pass

theorem paidA01 : DataA01.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesPaidA00
  exact pass

theorem paidA02 : DataA02.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesPaidA00
  exact pass

theorem paidA03 : DataA03.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesPaidA00
  exact pass

end Seven.Tables
