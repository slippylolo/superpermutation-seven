import ParallelPages
import OrbitP015
import OrbitP016
import OrbitP017
import OrbitP018
import OrbitP019

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP03 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP015),
    (fun _ => parallel grade OrbitP016),
    (fun _ => parallel grade OrbitP017),
    (fun _ => parallel grade OrbitP018),
    (fun _ => parallel grade OrbitP019)] = true := by
  native_decide

theorem OrbitP015_pass : check grade OrbitP015.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP03
  exact parallel_ok pass

theorem OrbitP016_pass : check grade OrbitP016.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP03
  exact parallel_ok pass

theorem OrbitP017_pass : check grade OrbitP017.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP03
  exact parallel_ok pass

theorem OrbitP018_pass : check grade OrbitP018.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP03
  exact parallel_ok pass

theorem OrbitP019_pass : check grade OrbitP019.flatten := by
  have pass := Seven.ParallelPages.fifth checkedPagesOrbitP03
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
