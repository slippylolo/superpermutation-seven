import ParallelPages
import OrbitP005
import OrbitP006
import OrbitP007
import OrbitP008
import OrbitP009

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP01 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP005),
    (fun _ => parallel grade OrbitP006),
    (fun _ => parallel grade OrbitP007),
    (fun _ => parallel grade OrbitP008),
    (fun _ => parallel grade OrbitP009)] = true := by
  native_decide

theorem OrbitP005_pass : check grade OrbitP005.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP01
  exact parallel_ok pass

theorem OrbitP006_pass : check grade OrbitP006.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP01
  exact parallel_ok pass

theorem OrbitP007_pass : check grade OrbitP007.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP01
  exact parallel_ok pass

theorem OrbitP008_pass : check grade OrbitP008.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP01
  exact parallel_ok pass

theorem OrbitP009_pass : check grade OrbitP009.flatten := by
  have pass := Seven.ParallelPages.fifth checkedPagesOrbitP01
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
