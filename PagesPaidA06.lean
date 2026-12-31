import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataA29
import SevenPlus.DataA30
import SevenPlus.DataA31
import SevenPlus.DataA32
import SevenPlus.DataA33

namespace Seven.Tables

open WholeGate
theorem checkedPagesPaidA06 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataA29 economic),
    (fun _ => parallelLists DataA30 economic),
    (fun _ => parallelLists DataA31 economic),
    (fun _ => parallelLists DataA32 economic),
    (fun _ => parallelLists DataA33 economic)] = true := by
  native_decide

theorem paidA29 : DataA29.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesPaidA06
  exact pass

theorem paidA30 : DataA30.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesPaidA06
  exact pass

theorem paidA31 : DataA31.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesPaidA06
  exact pass

theorem paidA32 : DataA32.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesPaidA06
  exact pass

theorem paidA33 : DataA33.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesPaidA06
  exact pass

end Seven.Tables
