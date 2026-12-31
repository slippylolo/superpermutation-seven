import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataA34
import SevenPlus.DataA35
import SevenPlus.DataA36
import SevenPlus.DataA37
import SevenPlus.DataA38

namespace Seven.Tables

open WholeGate
theorem checkedPagesPaidA07 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataA34 economic),
    (fun _ => parallelLists DataA35 economic),
    (fun _ => parallelLists DataA36 economic),
    (fun _ => parallelLists DataA37 economic),
    (fun _ => parallelLists DataA38 economic)] = true := by
  native_decide

theorem paidA34 : DataA34.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesPaidA07
  exact pass

theorem paidA35 : DataA35.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesPaidA07
  exact pass

theorem paidA36 : DataA36.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesPaidA07
  exact pass

theorem paidA37 : DataA37.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesPaidA07
  exact pass

theorem paidA38 : DataA38.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesPaidA07
  exact pass

end Seven.Tables
