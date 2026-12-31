import ParallelPages
import LowFastPack
import SevenPlus.DataA00
import SevenPlus.DataA01
import SevenPlus.DataA02
import SevenPlus.DataA03

namespace Seven.Tables


theorem checkedPagesPathsA00 : Seven.ParallelPages.all [
    (fun _ => Except.Low.quickRun DataA00 ()),
    (fun _ => Except.Low.quickRun DataA01 ()),
    (fun _ => Except.Low.quickRun DataA02 ()),
    (fun _ => Except.Low.quickRun DataA03 ())] = true := by
  native_decide

theorem jointlyA00 : Except.Low.quickRun DataA00 () = true := by
  have pass := Seven.ParallelPages.first checkedPagesPathsA00
  exact pass

theorem pathsA00 : DataA00.all paths = true :=
  (Except.Low.quick_ok jointlyA00).1

theorem jointlyA01 : Except.Low.quickRun DataA01 () = true := by
  have pass := Seven.ParallelPages.second checkedPagesPathsA00
  exact pass

theorem pathsA01 : DataA01.all paths = true :=
  (Except.Low.quick_ok jointlyA01).1

theorem jointlyA02 : Except.Low.quickRun DataA02 () = true := by
  have pass := Seven.ParallelPages.third checkedPagesPathsA00
  exact pass

theorem pathsA02 : DataA02.all paths = true :=
  (Except.Low.quick_ok jointlyA02).1

theorem jointlyA03 : Except.Low.quickRun DataA03 () = true := by
  have pass := Seven.ParallelPages.fourth checkedPagesPathsA00
  exact pass

theorem pathsA03 : DataA03.all paths = true :=
  (Except.Low.quick_ok jointlyA03).1

end Seven.Tables
