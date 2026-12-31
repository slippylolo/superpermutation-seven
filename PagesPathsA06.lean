import ParallelPages
import LowFastPack
import SevenPlus.DataA29
import SevenPlus.DataA30
import SevenPlus.DataA31
import SevenPlus.DataA32
import SevenPlus.DataA33

namespace Seven.Tables


theorem checkedPagesPathsA06 : Seven.ParallelPages.all [
    (fun _ => Except.Low.quickRun DataA29 ()),
    (fun _ => Except.Low.quickRun DataA30 ()),
    (fun _ => Except.Low.quickRun DataA31 ()),
    (fun _ => Except.Low.quickRun DataA32 ()),
    (fun _ => Except.Low.quickRun DataA33 ())] = true := by
  native_decide

theorem jointlyA29 : Except.Low.quickRun DataA29 () = true := by
  have pass := Seven.ParallelPages.first checkedPagesPathsA06
  exact pass

theorem pathsA29 : DataA29.all paths = true :=
  (Except.Low.quick_ok jointlyA29).1

theorem jointlyA30 : Except.Low.quickRun DataA30 () = true := by
  have pass := Seven.ParallelPages.second checkedPagesPathsA06
  exact pass

theorem pathsA30 : DataA30.all paths = true :=
  (Except.Low.quick_ok jointlyA30).1

theorem jointlyA31 : Except.Low.quickRun DataA31 () = true := by
  have pass := Seven.ParallelPages.third checkedPagesPathsA06
  exact pass

theorem pathsA31 : DataA31.all paths = true :=
  (Except.Low.quick_ok jointlyA31).1

theorem jointlyA32 : Except.Low.quickRun DataA32 () = true := by
  have pass := Seven.ParallelPages.fourth checkedPagesPathsA06
  exact pass

theorem pathsA32 : DataA32.all paths = true :=
  (Except.Low.quick_ok jointlyA32).1

theorem jointlyA33 : Except.Low.quickRun DataA33 () = true := by
  have pass := Seven.ParallelPages.fifth checkedPagesPathsA06
  exact pass

theorem pathsA33 : DataA33.all paths = true :=
  (Except.Low.quick_ok jointlyA33).1

end Seven.Tables
