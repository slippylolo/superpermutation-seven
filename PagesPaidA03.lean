import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataA14
import SevenPlus.DataA15
import SevenPlus.DataA16
import SevenPlus.DataA17
import SevenPlus.DataA18

namespace Seven.Tables

open WholeGate
theorem checkedPagesPaidA03 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataA14 economic),
    (fun _ => parallelLists DataA15 economic),
    (fun _ => parallelLists DataA16 economic),
    (fun _ => parallelLists DataA17 economic),
    (fun _ => parallelLists DataA18 economic)] = true := by
  native_decide

theorem paidA14 : DataA14.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesPaidA03
  exact pass

theorem paidA15 : DataA15.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesPaidA03
  exact pass

theorem paidA16 : DataA16.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesPaidA03
  exact pass

theorem paidA17 : DataA17.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesPaidA03
  exact pass

theorem paidA18 : DataA18.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesPaidA03
  exact pass

end Seven.Tables
