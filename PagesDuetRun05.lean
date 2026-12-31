import ParallelPages
import SevenPlus.ParallelLists
import Duets18
import CrossData
import DuetPages
import DuetTable
import DuetRoutes
import DuetProofPages
import Duets19
import Duets20
import Duets21

namespace Seven.PositiveBridge.Second


theorem checkedPagesDuetRun05 : Seven.ParallelPages.all [
    (fun _ => routeJob ⟨36864,2048,Duets18⟩),
    (fun _ => routeJob ⟨38912,2048,Duets19⟩),
    (fun _ => routeJob ⟨40960,2048,Duets20⟩),
    (fun _ => routeJob ⟨43008,2048,Duets21⟩)] = true := by
  native_decide

theorem route18 : tests PairPay.check x.groups decoder ⟨36864,2048,Duets18⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.first checkedPagesDuetRun05
  exact pass

theorem route19 : tests PairPay.check x.groups decoder ⟨38912,2048,Duets19⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.second checkedPagesDuetRun05
  exact pass

theorem route20 : tests PairPay.check x.groups decoder ⟨40960,2048,Duets20⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.third checkedPagesDuetRun05
  exact pass

theorem route21 : tests PairPay.check x.groups decoder ⟨43008,2048,Duets21⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.fourth checkedPagesDuetRun05
  exact pass

end Seven.PositiveBridge.Second
