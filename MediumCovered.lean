import SevenPlus.PaidW
import SevenPlus.CheckedW
import SevenPlus.TableSound
import MediumOwnPaid
import MediumLink
import SevenPlus.Sections
import SevenPlus.TableW
import Medium00
import Medium01
import Medium02
import Medium03
import Medium04
import Medium05
import Medium06
import Medium07
import Medium08

namespace Seven.PositiveBridge
open Tables
open WholeGate

set_option maxRecDepth 8192 in
theorem mediumAll : tableW.all mediumGuard = true :=
  allBoth mediumGuard _ _ medium00
    (allBoth mediumGuard _ _ medium01
    (allBoth mediumGuard _ _ medium02
    (allBoth mediumGuard _ _ medium03
    (allBoth mediumGuard _ _ medium04
    (allBoth mediumGuard _ _ medium05
    (allBoth mediumGuard _ _ medium06
    (allBoth mediumGuard _ _ medium07 medium08)))))))

theorem mediumCovered : MediumChecks := by
  exact mediumCheck
    (fun _ _ m => lookup tableW _ (fullyPaid tableW paidW) m)
    labelsW goodOwn (fun _ _ m => lookup tableW _ mediumAll m)

theorem sparseLong (arms : sparseArms) (bridge : sparseBridges) : SparseTests :=
  sparseRange mediumCovered arms bridge

end Seven.PositiveBridge
