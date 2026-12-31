import ParallelPages
import LowFastPack
import SevenPlus.DataA34
import SevenPlus.DataA35
import SevenPlus.DataA36
import SevenPlus.DataA37
import SevenPlus.DataA38

namespace Seven.Tables


theorem checkedPagesPathsA07 : Seven.ParallelPages.all [
    (fun _ => Except.Low.quickRun DataA34 ()),
    (fun _ => Except.Low.quickRun DataA35 ()),
    (fun _ => Except.Low.quickRun DataA36 ()),
    (fun _ => Except.Low.quickRun DataA37 ()),
    (fun _ => Except.Low.quickRun DataA38 ())] = true := by
  native_decide

theorem jointlyA34 : Except.Low.quickRun DataA34 () = true := by
  have pass := Seven.ParallelPages.first checkedPagesPathsA07
  exact pass

theorem pathsA34 : DataA34.all paths = true :=
  (Except.Low.quick_ok jointlyA34).1

theorem jointlyA35 : Except.Low.quickRun DataA35 () = true := by
  have pass := Seven.ParallelPages.second checkedPagesPathsA07
  exact pass

theorem pathsA35 : DataA35.all paths = true :=
  (Except.Low.quick_ok jointlyA35).1

theorem jointlyA36 : Except.Low.quickRun DataA36 () = true := by
  have pass := Seven.ParallelPages.third checkedPagesPathsA07
  exact pass

theorem pathsA36 : DataA36.all paths = true :=
  (Except.Low.quick_ok jointlyA36).1

theorem jointlyA37 : Except.Low.quickRun DataA37 () = true := by
  have pass := Seven.ParallelPages.fourth checkedPagesPathsA07
  exact pass

theorem pathsA37 : DataA37.all paths = true :=
  (Except.Low.quick_ok jointlyA37).1

theorem jointlyA38 : Except.Low.quickRun DataA38 () = true := by
  have pass := Seven.ParallelPages.fifth checkedPagesPathsA07
  exact pass

theorem pathsA38 : DataA38.all paths = true :=
  (Except.Low.quick_ok jointlyA38).1

end Seven.Tables
