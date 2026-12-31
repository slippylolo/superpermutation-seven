import ParallelPages
import LowFastPack
import SevenPlus.DataA09
import SevenPlus.DataA10
import SevenPlus.DataA11
import SevenPlus.DataA12
import SevenPlus.DataA13

namespace Seven.Tables


theorem checkedPagesPathsA02 : Seven.ParallelPages.all [
    (fun _ => Except.Low.quickRun DataA09 ()),
    (fun _ => Except.Low.quickRun DataA10 ()),
    (fun _ => Except.Low.quickRun DataA11 ()),
    (fun _ => Except.Low.quickRun DataA12 ()),
    (fun _ => Except.Low.quickRun DataA13 ())] = true := by
  native_decide

theorem jointlyA09 : Except.Low.quickRun DataA09 () = true := by
  have pass := Seven.ParallelPages.first checkedPagesPathsA02
  exact pass

theorem pathsA09 : DataA09.all paths = true :=
  (Except.Low.quick_ok jointlyA09).1

theorem jointlyA10 : Except.Low.quickRun DataA10 () = true := by
  have pass := Seven.ParallelPages.second checkedPagesPathsA02
  exact pass

theorem pathsA10 : DataA10.all paths = true :=
  (Except.Low.quick_ok jointlyA10).1

theorem jointlyA11 : Except.Low.quickRun DataA11 () = true := by
  have pass := Seven.ParallelPages.third checkedPagesPathsA02
  exact pass

theorem pathsA11 : DataA11.all paths = true :=
  (Except.Low.quick_ok jointlyA11).1

theorem jointlyA12 : Except.Low.quickRun DataA12 () = true := by
  have pass := Seven.ParallelPages.fourth checkedPagesPathsA02
  exact pass

theorem pathsA12 : DataA12.all paths = true :=
  (Except.Low.quick_ok jointlyA12).1

theorem jointlyA13 : Except.Low.quickRun DataA13 () = true := by
  have pass := Seven.ParallelPages.fifth checkedPagesPathsA02
  exact pass

theorem pathsA13 : DataA13.all paths = true :=
  (Except.Low.quick_ok jointlyA13).1

end Seven.Tables
