import ParallelPages
import LowFastPack
import SevenPlus.DataA14
import LowFixA15
import SevenPlus.DataA15
import SevenPlus.DataA16
import SevenPlus.DataA17
import SevenPlus.DataA18

namespace Seven.Tables


theorem checkedPagesPathsA03 : Seven.ParallelPages.all [
    (fun _ => Except.Low.quickRun DataA14 ()),
    (fun _ => Except.Low.quickFixRun DataA15 Except.Low.fixesA15 ()),
    (fun _ => Except.Low.quickRun DataA16 ()),
    (fun _ => Except.Low.quickRun DataA17 ()),
    (fun _ => Except.Low.quickRun DataA18 ())] = true := by
  native_decide

theorem jointlyA14 : Except.Low.quickRun DataA14 () = true := by
  have pass := Seven.ParallelPages.first checkedPagesPathsA03
  exact pass

theorem pathsA14 : DataA14.all paths = true :=
  (Except.Low.quick_ok jointlyA14).1

theorem jointlyA15 : Except.Low.quickFixRun DataA15 Except.Low.fixesA15 () = true := by
  have pass := Seven.ParallelPages.second checkedPagesPathsA03
  exact pass

theorem pathsA15 : DataA15.all paths = true :=
  (Except.Low.quickFix_ok jointlyA15).1

theorem jointlyA16 : Except.Low.quickRun DataA16 () = true := by
  have pass := Seven.ParallelPages.third checkedPagesPathsA03
  exact pass

theorem pathsA16 : DataA16.all paths = true :=
  (Except.Low.quick_ok jointlyA16).1

theorem jointlyA17 : Except.Low.quickRun DataA17 () = true := by
  have pass := Seven.ParallelPages.fourth checkedPagesPathsA03
  exact pass

theorem pathsA17 : DataA17.all paths = true :=
  (Except.Low.quick_ok jointlyA17).1

theorem jointlyA18 : Except.Low.quickRun DataA18 () = true := by
  have pass := Seven.ParallelPages.fifth checkedPagesPathsA03
  exact pass

theorem pathsA18 : DataA18.all paths = true :=
  (Except.Low.quick_ok jointlyA18).1

end Seven.Tables
