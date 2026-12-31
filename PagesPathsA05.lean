import ParallelPages
import LowFastPack
import SevenPlus.DataA24
import SevenPlus.DataA25
import SevenPlus.DataA26
import SevenPlus.DataA27
import SevenPlus.DataA28

namespace Seven.Tables


theorem checkedPagesPathsA05 : Seven.ParallelPages.all [
    (fun _ => Except.Low.quickRun DataA24 ()),
    (fun _ => Except.Low.quickRun DataA25 ()),
    (fun _ => Except.Low.quickRun DataA26 ()),
    (fun _ => Except.Low.quickRun DataA27 ()),
    (fun _ => Except.Low.quickRun DataA28 ())] = true := by
  native_decide

theorem jointlyA24 : Except.Low.quickRun DataA24 () = true := by
  have pass := Seven.ParallelPages.first checkedPagesPathsA05
  exact pass

theorem pathsA24 : DataA24.all paths = true :=
  (Except.Low.quick_ok jointlyA24).1

theorem jointlyA25 : Except.Low.quickRun DataA25 () = true := by
  have pass := Seven.ParallelPages.second checkedPagesPathsA05
  exact pass

theorem pathsA25 : DataA25.all paths = true :=
  (Except.Low.quick_ok jointlyA25).1

theorem jointlyA26 : Except.Low.quickRun DataA26 () = true := by
  have pass := Seven.ParallelPages.third checkedPagesPathsA05
  exact pass

theorem pathsA26 : DataA26.all paths = true :=
  (Except.Low.quick_ok jointlyA26).1

theorem jointlyA27 : Except.Low.quickRun DataA27 () = true := by
  have pass := Seven.ParallelPages.fourth checkedPagesPathsA05
  exact pass

theorem pathsA27 : DataA27.all paths = true :=
  (Except.Low.quick_ok jointlyA27).1

theorem jointlyA28 : Except.Low.quickRun DataA28 () = true := by
  have pass := Seven.ParallelPages.fifth checkedPagesPathsA05
  exact pass

theorem pathsA28 : DataA28.all paths = true :=
  (Except.Low.quick_ok jointlyA28).1

end Seven.Tables
