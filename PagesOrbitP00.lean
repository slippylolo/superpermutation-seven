import ParallelPages
import OrbitP001
import OrbitP002
import OrbitP003
import OrbitP004

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP00 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP001),
    (fun _ => parallel grade OrbitP002),
    (fun _ => parallel grade OrbitP003),
    (fun _ => parallel grade OrbitP004)] = true := by
  native_decide

theorem OrbitP001_pass : check grade OrbitP001.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP00
  exact parallel_ok pass

theorem OrbitP002_pass : check grade OrbitP002.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP00
  exact parallel_ok pass

theorem OrbitP003_pass : check grade OrbitP003.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP00
  exact parallel_ok pass

theorem OrbitP004_pass : check grade OrbitP004.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP00
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
