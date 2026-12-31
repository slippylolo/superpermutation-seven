import ParallelPages
import Voyage011
import Voyage012
import Voyage013
import Voyage014
import Voyage015

namespace Seven.Forest.Fare


theorem checkedPagesVoyage02 : Seven.ParallelPages.all [
    (fun _ => paid groupVoyage011),
    (fun _ => paid groupVoyage012),
    (fun _ => paid groupVoyage013),
    (fun _ => paid groupVoyage014),
    (fun _ => paid groupVoyage015)] = true := by
  native_decide

theorem okVoyage011 : paid groupVoyage011=true := by
  have pass := Seven.ParallelPages.first checkedPagesVoyage02
  exact pass

theorem okVoyage012 : paid groupVoyage012=true := by
  have pass := Seven.ParallelPages.second checkedPagesVoyage02
  exact pass

theorem okVoyage013 : paid groupVoyage013=true := by
  have pass := Seven.ParallelPages.third checkedPagesVoyage02
  exact pass

theorem okVoyage014 : paid groupVoyage014=true := by
  have pass := Seven.ParallelPages.fourth checkedPagesVoyage02
  exact pass

theorem okVoyage015 : paid groupVoyage015=true := by
  have pass := Seven.ParallelPages.fifth checkedPagesVoyage02
  exact pass

end Seven.Forest.Fare
