import ParallelPages
import SevenPlus.ParallelLists
import Duets00
import CrossData
import DuetPages
import DuetTable
import DuetRoutes
import DuetProofPages
import Duets01
import Duets02

namespace Seven.PositiveBridge.Second


theorem checkedPagesDuetRun00 : Seven.ParallelPages.all [
    (fun _ => routeJob ⟨0,2048,Duets00⟩),
    (fun _ => routeJob ⟨2048,2048,Duets01⟩),
    (fun _ => routeJob ⟨4096,2048,Duets02⟩)] = true := by
  native_decide

theorem route0 : tests PairPay.check x.groups decoder ⟨0,2048,Duets00⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.first checkedPagesDuetRun00
  exact pass

theorem route1 : tests PairPay.check x.groups decoder ⟨2048,2048,Duets01⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.second checkedPagesDuetRun00
  exact pass

theorem route2 : tests PairPay.check x.groups decoder ⟨4096,2048,Duets02⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.third checkedPagesDuetRun00
  exact pass

end Seven.PositiveBridge.Second
