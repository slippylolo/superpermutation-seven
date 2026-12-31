import ParallelPages
import OrbitP035
import OrbitP036
import OrbitP037
import OrbitP038
import OrbitP039

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP07 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP035),
    (fun _ => parallel grade OrbitP036),
    (fun _ => parallel grade OrbitP037),
    (fun _ => parallel grade OrbitP038),
    (fun _ => parallel grade OrbitP039)] = true := by
  native_decide

theorem OrbitP035_pass : check grade OrbitP035.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP07
  exact parallel_ok pass

theorem OrbitP036_pass : check grade OrbitP036.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP07
  exact parallel_ok pass

theorem OrbitP037_pass : check grade OrbitP037.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP07
  exact parallel_ok pass

theorem OrbitP038_pass : check grade OrbitP038.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP07
  exact parallel_ok pass

theorem OrbitP039_pass : check grade OrbitP039.flatten := by
  have pass := Seven.ParallelPages.fifth checkedPagesOrbitP07
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
