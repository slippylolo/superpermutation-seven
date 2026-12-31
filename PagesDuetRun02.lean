import ParallelPages
import SevenPlus.ParallelLists
import Duets07
import CrossData
import DuetPages
import DuetTable
import DuetRoutes
import DuetProofPages
import Duets08
import Duets09
import Duets10

namespace Seven.PositiveBridge.Second


theorem checkedPagesDuetRun02 : Seven.ParallelPages.all [
    (fun _ => routeJob ⟨14336,2048,Duets07⟩),
    (fun _ => routeJob ⟨16384,2048,Duets08⟩),
    (fun _ => routeJob ⟨18432,2048,Duets09⟩),
    (fun _ => routeJob ⟨20480,2048,Duets10⟩)] = true := by
  native_decide

theorem route7 : tests PairPay.check x.groups decoder ⟨14336,2048,Duets07⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.first checkedPagesDuetRun02
  exact pass

theorem route8 : tests PairPay.check x.groups decoder ⟨16384,2048,Duets08⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.second checkedPagesDuetRun02
  exact pass

theorem route9 : tests PairPay.check x.groups decoder ⟨18432,2048,Duets09⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.third checkedPagesDuetRun02
  exact pass

theorem route10 : tests PairPay.check x.groups decoder ⟨20480,2048,Duets10⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.fourth checkedPagesDuetRun02
  exact pass

end Seven.PositiveBridge.Second
