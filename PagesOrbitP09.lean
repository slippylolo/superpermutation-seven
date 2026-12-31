import ParallelPages
import OrbitP045
import OrbitP046
import OrbitP047
import OrbitP048
import OrbitP049

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP09 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP045),
    (fun _ => parallel grade OrbitP046),
    (fun _ => parallel grade OrbitP047),
    (fun _ => parallel grade OrbitP048),
    (fun _ => parallel grade OrbitP049)] = true := by
  native_decide

theorem OrbitP045_pass : check grade OrbitP045.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP09
  exact parallel_ok pass

theorem OrbitP046_pass : check grade OrbitP046.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP09
  exact parallel_ok pass

theorem OrbitP047_pass : check grade OrbitP047.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP09
  exact parallel_ok pass

theorem OrbitP048_pass : check grade OrbitP048.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP09
  exact parallel_ok pass

theorem OrbitP049_pass : check grade OrbitP049.flatten := by
  have pass := Seven.ParallelPages.fifth checkedPagesOrbitP09
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
