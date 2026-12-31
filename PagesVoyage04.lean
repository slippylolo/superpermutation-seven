import ParallelPages
import Voyage022
import Voyage023
import Voyage024
import Voyage025
import Voyage026

namespace Seven.Forest.Fare


theorem checkedPagesVoyage04 : Seven.ParallelPages.all [
    (fun _ => paid groupVoyage022),
    (fun _ => paid groupVoyage023),
    (fun _ => paid groupVoyage024),
    (fun _ => paid groupVoyage025),
    (fun _ => paid groupVoyage026)] = true := by
  native_decide

theorem okVoyage022 : paid groupVoyage022=true := by
  have pass := Seven.ParallelPages.first checkedPagesVoyage04
  exact pass

theorem okVoyage023 : paid groupVoyage023=true := by
  have pass := Seven.ParallelPages.second checkedPagesVoyage04
  exact pass

theorem okVoyage024 : paid groupVoyage024=true := by
  have pass := Seven.ParallelPages.third checkedPagesVoyage04
  exact pass

theorem okVoyage025 : paid groupVoyage025=true := by
  have pass := Seven.ParallelPages.fourth checkedPagesVoyage04
  exact pass

theorem okVoyage026 : paid groupVoyage026=true := by
  have pass := Seven.ParallelPages.fifth checkedPagesVoyage04
  exact pass

end Seven.Forest.Fare
