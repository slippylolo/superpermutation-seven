import ParallelPages
import SevenPlus.ParallelLists
import SevenPlus.PaidTest
import SevenPlus.DataT00
import SevenPlus.DataT01
import SevenPlus.DataT02
import SevenPlus.DataT03
import SevenPlus.DataT04

namespace Seven.Tables

open WholeGate
theorem checkedPagesPaidT00 : Seven.ParallelPages.all [
    (fun _ => parallelLists DataT00 economic),
    (fun _ => parallelLists DataT01 economic),
    (fun _ => parallelLists DataT02 economic),
    (fun _ => parallelLists DataT03 economic),
    (fun _ => parallelLists DataT04 economic)] = true := by
  native_decide

theorem paidT00 : DataT00.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.first checkedPagesPaidT00
  exact pass

theorem paidT01 : DataT01.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.second checkedPagesPaidT00
  exact pass

theorem paidT02 : DataT02.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.third checkedPagesPaidT00
  exact pass

theorem paidT03 : DataT03.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fourth checkedPagesPaidT00
  exact pass

theorem paidT04 : DataT04.all economic = true := by
  apply checkedLists
  have pass := Seven.ParallelPages.fifth checkedPagesPaidT00
  exact pass

end Seven.Tables
