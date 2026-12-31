import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataA24
import SevenPlus.DataA25
import SevenPlus.DataA26
import SevenPlus.DataA27
import SevenPlus.DataA28

namespace Seven.Tables

open WholeGate
theorem checkedPagesPaidA05 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataA24 economic),
    (fun _ => parallelLists DataA25 economic),
    (fun _ => parallelLists DataA26 economic),
    (fun _ => parallelLists DataA27 economic),
    (fun _ => parallelLists DataA28 economic)] = true := by
  native_decide

theorem paidA24 : DataA24.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesPaidA05
  exact pass

theorem paidA25 : DataA25.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesPaidA05
  exact pass

theorem paidA26 : DataA26.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesPaidA05
  exact pass

theorem paidA27 : DataA27.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesPaidA05
  exact pass

theorem paidA28 : DataA28.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesPaidA05
  exact pass

end Seven.Tables
