import ParallelPages
import OrbitP040
import OrbitP041
import OrbitP042
import OrbitP043
import OrbitP044

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP08 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP040),
    (fun _ => parallel grade OrbitP041),
    (fun _ => parallel grade OrbitP042),
    (fun _ => parallel grade OrbitP043),
    (fun _ => parallel grade OrbitP044)] = true := by
  native_decide

theorem OrbitP040_pass : check grade OrbitP040.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP08
  exact parallel_ok pass

theorem OrbitP041_pass : check grade OrbitP041.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP08
  exact parallel_ok pass

theorem OrbitP042_pass : check grade OrbitP042.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP08
  exact parallel_ok pass

theorem OrbitP043_pass : check grade OrbitP043.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP08
  exact parallel_ok pass

theorem OrbitP044_pass : check grade OrbitP044.flatten := by
  have pass := Seven.ParallelPages.fifth checkedPagesOrbitP08
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
