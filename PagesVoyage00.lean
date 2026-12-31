import ParallelPages
import Voyage000
import Voyage001
import Voyage002
import Voyage003
import Voyage004

namespace Seven.Forest.Fare


theorem checkedPagesVoyage00 : Seven.ParallelPages.all [
    (fun _ => paid groupVoyage000),
    (fun _ => paid groupVoyage001),
    (fun _ => paid groupVoyage002),
    (fun _ => paid groupVoyage003),
    (fun _ => paid groupVoyage004)] = true := by
  native_decide

theorem okVoyage000 : paid groupVoyage000=true := by
  have pass := Seven.ParallelPages.first checkedPagesVoyage00
  exact pass

theorem okVoyage001 : paid groupVoyage001=true := by
  have pass := Seven.ParallelPages.second checkedPagesVoyage00
  exact pass

theorem okVoyage002 : paid groupVoyage002=true := by
  have pass := Seven.ParallelPages.third checkedPagesVoyage00
  exact pass

theorem okVoyage003 : paid groupVoyage003=true := by
  have pass := Seven.ParallelPages.fourth checkedPagesVoyage00
  exact pass

theorem okVoyage004 : paid groupVoyage004=true := by
  have pass := Seven.ParallelPages.fifth checkedPagesVoyage00
  exact pass

end Seven.Forest.Fare
