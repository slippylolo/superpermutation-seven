import ParallelPages
import LowFastPack
import LowFixT00
import SevenPlus.DataT00
import LowFixT01
import SevenPlus.DataT01
import SevenPlus.DataT02
import SevenPlus.DataT03
import LowFixT04
import SevenPlus.DataT04

namespace Seven.Tables


theorem checkedPagesPathsT00 : Seven.ParallelPages.all [
    (fun _ => Except.Low.quickFixRun DataT00 Except.Low.fixesT00 ()),
    (fun _ => Except.Low.quickFixRun DataT01 Except.Low.fixesT01 ()),
    (fun _ => Except.Low.quickRun DataT02 ()),
    (fun _ => Except.Low.quickRun DataT03 ()),
    (fun _ => Except.Low.quickFixRun DataT04 Except.Low.fixesT04 ())] = true := by
  native_decide

theorem jointlyT00 : Except.Low.quickFixRun DataT00 Except.Low.fixesT00 () = true := by
  have pass := Seven.ParallelPages.first checkedPagesPathsT00
  exact pass

theorem pathsT00 : DataT00.all paths = true :=
  (Except.Low.quickFix_ok jointlyT00).1

theorem jointlyT01 : Except.Low.quickFixRun DataT01 Except.Low.fixesT01 () = true := by
  have pass := Seven.ParallelPages.second checkedPagesPathsT00
  exact pass

theorem pathsT01 : DataT01.all paths = true :=
  (Except.Low.quickFix_ok jointlyT01).1

theorem jointlyT02 : Except.Low.quickRun DataT02 () = true := by
  have pass := Seven.ParallelPages.third checkedPagesPathsT00
  exact pass

theorem pathsT02 : DataT02.all paths = true :=
  (Except.Low.quick_ok jointlyT02).1

theorem jointlyT03 : Except.Low.quickRun DataT03 () = true := by
  have pass := Seven.ParallelPages.fourth checkedPagesPathsT00
  exact pass

theorem pathsT03 : DataT03.all paths = true :=
  (Except.Low.quick_ok jointlyT03).1

theorem jointlyT04 : Except.Low.quickFixRun DataT04 Except.Low.fixesT04 () = true := by
  have pass := Seven.ParallelPages.fifth checkedPagesPathsT00
  exact pass

theorem pathsT04 : DataT04.all paths = true :=
  (Except.Low.quickFix_ok jointlyT04).1

end Seven.Tables
