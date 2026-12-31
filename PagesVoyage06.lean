import ParallelPages
import Voyage033
import Voyage034
import Voyage035
import Voyage036
import Voyage037

namespace Seven.Forest.Fare


theorem checkedPagesVoyage06 : Seven.ParallelPages.all [
    (fun _ => paid groupVoyage033),
    (fun _ => paid groupVoyage034),
    (fun _ => paid groupVoyage035),
    (fun _ => paid groupVoyage036),
    (fun _ => paid groupVoyage037)] = true := by
  native_decide

theorem okVoyage033 : paid groupVoyage033=true := by
  have pass := Seven.ParallelPages.first checkedPagesVoyage06
  exact pass

theorem okVoyage034 : paid groupVoyage034=true := by
  have pass := Seven.ParallelPages.second checkedPagesVoyage06
  exact pass

theorem okVoyage035 : paid groupVoyage035=true := by
  have pass := Seven.ParallelPages.third checkedPagesVoyage06
  exact pass

theorem okVoyage036 : paid groupVoyage036=true := by
  have pass := Seven.ParallelPages.fourth checkedPagesVoyage06
  exact pass

theorem okVoyage037 : paid groupVoyage037=true := by
  have pass := Seven.ParallelPages.fifth checkedPagesVoyage06
  exact pass

end Seven.Forest.Fare
