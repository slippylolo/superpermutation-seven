import ParallelPages
import LowFastPack
import SevenPlus.DataA19
import SevenPlus.DataA20
import SevenPlus.DataA21
import SevenPlus.DataA22
import SevenPlus.DataA23

namespace Seven.Tables


theorem checkedPagesPathsA04 : Seven.ParallelPages.all [
    (fun _ => Except.Low.quickRun DataA19 ()),
    (fun _ => Except.Low.quickRun DataA20 ()),
    (fun _ => Except.Low.quickRun DataA21 ()),
    (fun _ => Except.Low.quickRun DataA22 ()),
    (fun _ => Except.Low.quickRun DataA23 ())] = true := by
  native_decide

theorem jointlyA19 : Except.Low.quickRun DataA19 () = true := by
  have pass := Seven.ParallelPages.first checkedPagesPathsA04
  exact pass

theorem pathsA19 : DataA19.all paths = true :=
  (Except.Low.quick_ok jointlyA19).1

theorem jointlyA20 : Except.Low.quickRun DataA20 () = true := by
  have pass := Seven.ParallelPages.second checkedPagesPathsA04
  exact pass

theorem pathsA20 : DataA20.all paths = true :=
  (Except.Low.quick_ok jointlyA20).1

theorem jointlyA21 : Except.Low.quickRun DataA21 () = true := by
  have pass := Seven.ParallelPages.third checkedPagesPathsA04
  exact pass

theorem pathsA21 : DataA21.all paths = true :=
  (Except.Low.quick_ok jointlyA21).1

theorem jointlyA22 : Except.Low.quickRun DataA22 () = true := by
  have pass := Seven.ParallelPages.fourth checkedPagesPathsA04
  exact pass

theorem pathsA22 : DataA22.all paths = true :=
  (Except.Low.quick_ok jointlyA22).1

theorem jointlyA23 : Except.Low.quickRun DataA23 () = true := by
  have pass := Seven.ParallelPages.fifth checkedPagesPathsA04
  exact pass

theorem pathsA23 : DataA23.all paths = true :=
  (Except.Low.quick_ok jointlyA23).1

end Seven.Tables
