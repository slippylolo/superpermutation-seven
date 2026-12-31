import ParallelPages
import OrbitP030
import OrbitP031
import OrbitP032
import OrbitP033
import OrbitP034

namespace Seven.PositiveBridge.High.Orbit


theorem checkedPagesOrbitP06 : Seven.ParallelPages.all [
    (fun _ => parallel grade OrbitP030),
    (fun _ => parallel grade OrbitP031),
    (fun _ => parallel grade OrbitP032),
    (fun _ => parallel grade OrbitP033),
    (fun _ => parallel grade OrbitP034)] = true := by
  native_decide

theorem OrbitP030_pass : check grade OrbitP030.flatten := by
  have pass := Seven.ParallelPages.first checkedPagesOrbitP06
  exact parallel_ok pass

theorem OrbitP031_pass : check grade OrbitP031.flatten := by
  have pass := Seven.ParallelPages.second checkedPagesOrbitP06
  exact parallel_ok pass

theorem OrbitP032_pass : check grade OrbitP032.flatten := by
  have pass := Seven.ParallelPages.third checkedPagesOrbitP06
  exact parallel_ok pass

theorem OrbitP033_pass : check grade OrbitP033.flatten := by
  have pass := Seven.ParallelPages.fourth checkedPagesOrbitP06
  exact parallel_ok pass

theorem OrbitP034_pass : check grade OrbitP034.flatten := by
  have pass := Seven.ParallelPages.fifth checkedPagesOrbitP06
  exact parallel_ok pass

end Seven.PositiveBridge.High.Orbit
