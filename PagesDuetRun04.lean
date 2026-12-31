import ParallelPages
import SevenPlus.ParallelLists
import Duets14
import CrossData
import DuetPages
import DuetTable
import DuetRoutes
import DuetProofPages
import Duets15
import Duets16
import Duets17

namespace Seven.PositiveBridge.Second


theorem checkedPagesDuetRun04 : Seven.ParallelPages.all [
    (fun _ => routeJob ⟨28672,2048,Duets14⟩),
    (fun _ => routeJob ⟨30720,2048,Duets15⟩),
    (fun _ => routeJob ⟨32768,2048,Duets16⟩),
    (fun _ => routeJob ⟨34816,2048,Duets17⟩)] = true := by
  native_decide

theorem route14 : tests PairPay.check x.groups decoder ⟨28672,2048,Duets14⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.first checkedPagesDuetRun04
  exact pass

theorem route15 : tests PairPay.check x.groups decoder ⟨30720,2048,Duets15⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.second checkedPagesDuetRun04
  exact pass

theorem route16 : tests PairPay.check x.groups decoder ⟨32768,2048,Duets16⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.third checkedPagesDuetRun04
  exact pass

theorem route17 : tests PairPay.check x.groups decoder ⟨34816,2048,Duets17⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.fourth checkedPagesDuetRun04
  exact pass

end Seven.PositiveBridge.Second
