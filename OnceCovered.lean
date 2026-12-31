import SevenPlus.PaidW
import SevenPlus.CheckedW
import SevenPlus.TableSound
import OnceSound
import SevenPlus.Sections
import SevenPlus.TableW
import Once00
import Once01
import Once02
import Once03
import Once04
import Once05
import Once06
import Once07
import Once08

namespace Seven.PositiveBridge
open Tables
open WholeGate

set_option maxRecDepth 8192 in
theorem onceAll : tableW.all onceGuard = true :=
  allBoth onceGuard _ _ once00
    (allBoth onceGuard _ _ once01
    (allBoth onceGuard _ _ once02
    (allBoth onceGuard _ _ once03
    (allBoth onceGuard _ _ once04
    (allBoth onceGuard _ _ once05
    (allBoth onceGuard _ _ once06
    (allBoth onceGuard _ _ once07 once08)))))))

theorem oneCovered : OneCheck := by
  exact oneCheck
    (fun _ _ m => lookup tableW _ (fullyPaid tableW paidW) m)
    labelsW (fun _ _ m => lookup tableW _ onceAll m)

end Seven.PositiveBridge
