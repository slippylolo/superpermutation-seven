import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataA19
import SevenPlus.DataA20
import SevenPlus.DataA21
import SevenPlus.DataA22
import SevenPlus.DataA23

namespace Seven.Tables

open WholeGate
theorem checkedPagesPaidA04 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataA19 economic),
    (fun _ => parallelLists DataA20 economic),
    (fun _ => parallelLists DataA21 economic),
    (fun _ => parallelLists DataA22 economic),
    (fun _ => parallelLists DataA23 economic)] = true := by
  native_decide

theorem paidA19 : DataA19.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesPaidA04
  exact pass

theorem paidA20 : DataA20.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesPaidA04
  exact pass

theorem paidA21 : DataA21.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesPaidA04
  exact pass

theorem paidA22 : DataA22.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesPaidA04
  exact pass

theorem paidA23 : DataA23.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesPaidA04
  exact pass

end Seven.Tables
