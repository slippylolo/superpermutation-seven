import ParallelPages
import Voyage027
import Voyage028
import Voyage029
import Voyage030
import Voyage031
import Voyage032

namespace Seven.Forest.Fare


theorem checkedPagesVoyage05 : Seven.ParallelPages.all [
    (fun _ => paid groupVoyage027),
    (fun _ => paid groupVoyage028),
    (fun _ => paid groupVoyage029),
    (fun _ => paid groupVoyage030),
    (fun _ => paid groupVoyage031),
    (fun _ => paid groupVoyage032)] = true := by
  native_decide

theorem okVoyage027 : paid groupVoyage027=true := by
  have pass := Seven.ParallelPages.first checkedPagesVoyage05
  exact pass

theorem okVoyage028 : paid groupVoyage028=true := by
  have pass := Seven.ParallelPages.second checkedPagesVoyage05
  exact pass

theorem okVoyage029 : paid groupVoyage029=true := by
  have pass := Seven.ParallelPages.third checkedPagesVoyage05
  exact pass

theorem okVoyage030 : paid groupVoyage030=true := by
  have pass := Seven.ParallelPages.fourth checkedPagesVoyage05
  exact pass

theorem okVoyage031 : paid groupVoyage031=true := by
  have pass := Seven.ParallelPages.fifth checkedPagesVoyage05
  exact pass

theorem okVoyage032 : paid groupVoyage032=true := by
  have pass := Seven.ParallelPages.sixth checkedPagesVoyage05
  exact pass

end Seven.Forest.Fare
