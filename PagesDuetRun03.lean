import ParallelPages
import SevenPlus.ParallelLists
import Duets11
import CrossData
import DuetPages
import DuetTable
import DuetRoutes
import DuetProofPages
import Duets12
import Duets13

namespace Seven.PositiveBridge.Second


theorem checkedPagesDuetRun03 : Seven.ParallelPages.all [
    (fun _ => routeJob ⟨22528,2048,Duets11⟩),
    (fun _ => routeJob ⟨24576,2048,Duets12⟩),
    (fun _ => routeJob ⟨26624,2048,Duets13⟩)] = true := by
  native_decide

theorem route11 : tests PairPay.check x.groups decoder ⟨22528,2048,Duets11⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.first checkedPagesDuetRun03
  exact pass

theorem route12 : tests PairPay.check x.groups decoder ⟨24576,2048,Duets12⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.second checkedPagesDuetRun03
  exact pass

theorem route13 : tests PairPay.check x.groups decoder ⟨26624,2048,Duets13⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.third checkedPagesDuetRun03
  exact pass

end Seven.PositiveBridge.Second
