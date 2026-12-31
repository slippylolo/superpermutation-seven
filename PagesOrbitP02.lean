import ParallelPages
import OrbitP010
import OrbitP011
import OrbitP012
import OrbitP013
import OrbitP014

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP02 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP010),
    (fun _ => parallel grade OrbitP011),
    (fun _ => parallel grade OrbitP012),
    (fun _ => parallel grade OrbitP013),
    (fun _ => parallel grade OrbitP014)] = true := by
  native_decide

theorem OrbitP010_pass : check grade OrbitP010.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP02
  exact parallel_ok pass

theorem OrbitP011_pass : check grade OrbitP011.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP02
  exact parallel_ok pass

theorem OrbitP012_pass : check grade OrbitP012.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP02
  exact parallel_ok pass

theorem OrbitP013_pass : check grade OrbitP013.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP02
  exact parallel_ok pass

theorem OrbitP014_pass : check grade OrbitP014.flatten := by
  have pass := Seven.ParallelPages.fifth checkedPagesOrbitP02
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
