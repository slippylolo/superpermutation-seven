import ParallelPages
import LowFastPack
import SevenPlus.DataA04
import SevenPlus.DataA05
import SevenPlus.DataA06
import SevenPlus.DataA07
import SevenPlus.DataA08

namespace Seven.Tables


theorem checkedPagesPathsA01 : Seven.ParallelPages.all [
    (fun _ => Except.Low.quickRun DataA04 ()),
    (fun _ => Except.Low.quickRun DataA05 ()),
    (fun _ => Except.Low.quickRun DataA06 ()),
    (fun _ => Except.Low.quickRun DataA07 ()),
    (fun _ => Except.Low.quickRun DataA08 ())] = true := by
  native_decide

theorem jointlyA04 : Except.Low.quickRun DataA04 () = true := by
  have pass := Seven.ParallelPages.first checkedPagesPathsA01
  exact pass

theorem pathsA04 : DataA04.all paths = true :=
  (Except.Low.quick_ok jointlyA04).1

theorem jointlyA05 : Except.Low.quickRun DataA05 () = true := by
  have pass := Seven.ParallelPages.second checkedPagesPathsA01
  exact pass

theorem pathsA05 : DataA05.all paths = true :=
  (Except.Low.quick_ok jointlyA05).1

theorem jointlyA06 : Except.Low.quickRun DataA06 () = true := by
  have pass := Seven.ParallelPages.third checkedPagesPathsA01
  exact pass

theorem pathsA06 : DataA06.all paths = true :=
  (Except.Low.quick_ok jointlyA06).1

theorem jointlyA07 : Except.Low.quickRun DataA07 () = true := by
  have pass := Seven.ParallelPages.fourth checkedPagesPathsA01
  exact pass

theorem pathsA07 : DataA07.all paths = true :=
  (Except.Low.quick_ok jointlyA07).1

theorem jointlyA08 : Except.Low.quickRun DataA08 () = true := by
  have pass := Seven.ParallelPages.fifth checkedPagesPathsA01
  exact pass

theorem pathsA08 : DataA08.all paths = true :=
  (Except.Low.quick_ok jointlyA08).1

end Seven.Tables
