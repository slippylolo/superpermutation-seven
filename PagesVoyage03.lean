import ParallelPages
import Voyage016
import Voyage017
import Voyage018
import Voyage019
import Voyage020
import Voyage021

namespace Seven.Forest.Fare


theorem checkedPagesVoyage03 : Seven.ParallelPages.all [
    (fun _ => paid groupVoyage016),
    (fun _ => paid groupVoyage017),
    (fun _ => paid groupVoyage018),
    (fun _ => paid groupVoyage019),
    (fun _ => paid groupVoyage020),
    (fun _ => paid groupVoyage021)] = true := by
  native_decide

theorem okVoyage016 : paid groupVoyage016=true := by
  have pass := Seven.ParallelPages.first checkedPagesVoyage03
  exact pass

theorem okVoyage017 : paid groupVoyage017=true := by
  have pass := Seven.ParallelPages.second checkedPagesVoyage03
  exact pass

theorem okVoyage018 : paid groupVoyage018=true := by
  have pass := Seven.ParallelPages.third checkedPagesVoyage03
  exact pass

theorem okVoyage019 : paid groupVoyage019=true := by
  have pass := Seven.ParallelPages.fourth checkedPagesVoyage03
  exact pass

theorem okVoyage020 : paid groupVoyage020=true := by
  have pass := Seven.ParallelPages.fifth checkedPagesVoyage03
  exact pass

theorem okVoyage021 : paid groupVoyage021=true := by
  have pass := Seven.ParallelPages.sixth checkedPagesVoyage03
  exact pass

end Seven.Forest.Fare
