import ParallelPages
import Voyage005
import Voyage006
import Voyage007
import Voyage008
import Voyage009
import Voyage010

namespace Seven.Forest.Fare


theorem checkedPagesVoyage01 : Seven.ParallelPages.all [
    (fun _ => paid groupVoyage005),
    (fun _ => paid groupVoyage006),
    (fun _ => paid groupVoyage007),
    (fun _ => paid groupVoyage008),
    (fun _ => paid groupVoyage009),
    (fun _ => paid groupVoyage010)] = true := by
  native_decide

theorem okVoyage005 : paid groupVoyage005=true := by
  have pass := Seven.ParallelPages.first checkedPagesVoyage01
  exact pass

theorem okVoyage006 : paid groupVoyage006=true := by
  have pass := Seven.ParallelPages.second checkedPagesVoyage01
  exact pass

theorem okVoyage007 : paid groupVoyage007=true := by
  have pass := Seven.ParallelPages.third checkedPagesVoyage01
  exact pass

theorem okVoyage008 : paid groupVoyage008=true := by
  have pass := Seven.ParallelPages.fourth checkedPagesVoyage01
  exact pass

theorem okVoyage009 : paid groupVoyage009=true := by
  have pass := Seven.ParallelPages.fifth checkedPagesVoyage01
  exact pass

theorem okVoyage010 : paid groupVoyage010=true := by
  have pass := Seven.ParallelPages.sixth checkedPagesVoyage01
  exact pass

end Seven.Forest.Fare
