import ParallelPages
import OrbitP025
import OrbitP026
import OrbitP027
import OrbitP028
import OrbitP029

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP05 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP025),
    (fun _ => parallel grade OrbitP026),
    (fun _ => parallel grade OrbitP027),
    (fun _ => parallel grade OrbitP028),
    (fun _ => parallel grade OrbitP029)] = true := by
  native_decide

theorem OrbitP025_pass : check grade OrbitP025.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP05
  exact parallel_ok pass

theorem OrbitP026_pass : check grade OrbitP026.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP05
  exact parallel_ok pass

theorem OrbitP027_pass : check grade OrbitP027.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP05
  exact parallel_ok pass

theorem OrbitP028_pass : check grade OrbitP028.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP05
  exact parallel_ok pass

theorem OrbitP029_pass : check grade OrbitP029.flatten := by
  have pass := Seven.ParallelPages.fifth checkedPagesOrbitP05
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
