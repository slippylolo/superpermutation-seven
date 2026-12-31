import ParallelPages
import SevenPlus.ParallelLists
import Duets22
import CrossData
import DuetPages
import DuetTable
import DuetRoutes
import DuetProofPages
import Duets23
import Duets24
import Duets25

namespace Seven.PositiveBridge.Second


theorem checkedPagesDuetRun06 : Seven.ParallelPages.all [
    (fun _ => routeJob ⟨45056,2048,Duets22⟩),
    (fun _ => routeJob ⟨47104,2048,Duets23⟩),
    (fun _ => routeJob ⟨49152,2048,Duets24⟩),
    (fun _ => routeJob ⟨51200,387,Duets25⟩)] = true := by
  native_decide

theorem route22 : tests PairPay.check x.groups decoder ⟨45056,2048,Duets22⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.first checkedPagesDuetRun06
  exact pass

theorem route23 : tests PairPay.check x.groups decoder ⟨47104,2048,Duets23⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.second checkedPagesDuetRun06
  exact pass

theorem route24 : tests PairPay.check x.groups decoder ⟨49152,2048,Duets24⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.third checkedPagesDuetRun06
  exact pass

theorem route25 : tests PairPay.check x.groups decoder ⟨51200,387,Duets25⟩ = true := by
  apply routedPage
  have pass := Seven.ParallelPages.fourth checkedPagesDuetRun06
  exact pass

end Seven.PositiveBridge.Second
