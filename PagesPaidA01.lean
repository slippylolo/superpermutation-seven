import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataA04
import SevenPlus.DataA05
import SevenPlus.DataA06
import SevenPlus.DataA07
import SevenPlus.DataA08

namespace Seven.Tables

open WholeGate
theorem checkedPagesPaidA01 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataA04 economic),
    (fun _ => parallelLists DataA05 economic),
    (fun _ => parallelLists DataA06 economic),
    (fun _ => parallelLists DataA07 economic),
    (fun _ => parallelLists DataA08 economic)] = true := by
  native_decide

theorem paidA04 : DataA04.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesPaidA01
  exact pass

theorem paidA05 : DataA05.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesPaidA01
  exact pass

theorem paidA06 : DataA06.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesPaidA01
  exact pass

theorem paidA07 : DataA07.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesPaidA01
  exact pass

theorem paidA08 : DataA08.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesPaidA01
  exact pass

end Seven.Tables
