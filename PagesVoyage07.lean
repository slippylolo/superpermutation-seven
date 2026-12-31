import ParallelPages
import Voyage038
import Voyage039
import Voyage040
import Voyage041
import Voyage042
import Voyage043

namespace Seven.Forest.Fare


theorem checkedPagesVoyage07 : Seven.ParallelPages.all [
    (fun _ => paid groupVoyage038),
    (fun _ => paid groupVoyage039),
    (fun _ => paid groupVoyage040),
    (fun _ => paid groupVoyage041),
    (fun _ => paid groupVoyage042),
    (fun _ => paid groupVoyage043)] = true := by
  native_decide

theorem okVoyage038 : paid groupVoyage038=true := by
  have pass := Seven.ParallelPages.first checkedPagesVoyage07
  exact pass

theorem okVoyage039 : paid groupVoyage039=true := by
  have pass := Seven.ParallelPages.second checkedPagesVoyage07
  exact pass

theorem okVoyage040 : paid groupVoyage040=true := by
  have pass := Seven.ParallelPages.third checkedPagesVoyage07
  exact pass

theorem okVoyage041 : paid groupVoyage041=true := by
  have pass := Seven.ParallelPages.fourth checkedPagesVoyage07
  exact pass

theorem okVoyage042 : paid groupVoyage042=true := by
  have pass := Seven.ParallelPages.fifth checkedPagesVoyage07
  exact pass

theorem okVoyage043 : paid groupVoyage043=true := by
  have pass := Seven.ParallelPages.sixth checkedPagesVoyage07
  exact pass

end Seven.Forest.Fare
