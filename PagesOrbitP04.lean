import ParallelPages
import OrbitP020
import OrbitP021
import OrbitP022
import OrbitP023
import OrbitP024

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP04 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP020),
    (fun _ => parallel grade OrbitP021),
    (fun _ => parallel grade OrbitP022),
    (fun _ => parallel grade OrbitP023),
    (fun _ => parallel grade OrbitP024)] = true := by
  native_decide

theorem OrbitP020_pass : check grade OrbitP020.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP04
  exact parallel_ok pass

theorem OrbitP021_pass : check grade OrbitP021.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP04
  exact parallel_ok pass

theorem OrbitP022_pass : check grade OrbitP022.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP04
  exact parallel_ok pass

theorem OrbitP023_pass : check grade OrbitP023.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP04
  exact parallel_ok pass

theorem OrbitP024_pass : check grade OrbitP024.flatten := by
  have pass := Seven.ParallelPages.fifth checkedPagesOrbitP04
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
