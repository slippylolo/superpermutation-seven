import SevenPlus.PaidW
import SevenPlus.CheckedW
import SevenPlus.TableSound
import TwinSound
import SevenPlus.Sections
import SevenPlus.TableW
import Twin00
import Twin01
import Twin02
import Twin03
import Twin04
import Twin05
import Twin06
import Twin07
import Twin08

namespace Seven.PositiveBridge
open Tables
open WholeGate

set_option maxRecDepth 8192 in
theorem twinAll : tableW.all twin = true :=
  allBoth twin _ _ twin00
    (allBoth twin _ _ twin01
    (allBoth twin _ _ twin02
    (allBoth twin _ _ twin03
    (allBoth twin _ _ twin04
    (allBoth twin _ _ twin05
    (allBoth twin _ _ twin06
    (allBoth twin _ _ twin07 twin08)))))))

theorem pairCovered : PairCheck := by
  exact pairCheck
    (fun _ _ m => lookup tableW _ (fullyPaid tableW paidW) m)
    labelsW (fun _ _ m => lookup tableW _ twinAll m)

end Seven.PositiveBridge
