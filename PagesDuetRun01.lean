import ParallelPages
import SevenPlus.ParallelLists
import Duets03
import CrossData
import DuetPages
import DuetTable
import DuetRoutes
import DuetProofPages
import Duets04
import Duets05
import Duets06

namespace Seven.PositiveBridge.Second


theorem checkedPagesDuetRun01 : Seven.ParallelPages.all [
    (fun _ => routeJob ⟨6144,2048,Duets03⟩),
    (fun _ => routeJob ⟨8192,2048,Duets04⟩),
    (fun _ => routeJob ⟨10240,2048,Duets05⟩),
    (fun _ => routeJob ⟨12288,2048,Duets06⟩)] = true := by
  native_decide

theorem route3 : tests PairPay.check x.groups decoder ⟨6144,2048,Duets03⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.first checkedPagesDuetRun01
  exact pass

theorem route4 : tests PairPay.check x.groups decoder ⟨8192,2048,Duets04⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.second checkedPagesDuetRun01
  exact pass

theorem route5 : tests PairPay.check x.groups decoder ⟨10240,2048,Duets05⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.third checkedPagesDuetRun01
  exact pass

theorem route6 : tests PairPay.check x.groups decoder ⟨12288,2048,Duets06⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.fourth checkedPagesDuetRun01
  exact pass

end Seven.PositiveBridge.Second
