import SevenPlus.TipData
namespace Beginnings.Tip210
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def listed (cost : Nat) (offset : Int) (rs : List Row) :=
  labels.any fun lab => lab.cost == cost && lab.offset == offset && lab.prior == rs

theorem direct : listed 21 (-21) [single] = true := by decide +kernel
theorem count : labels.length = 35 := by decide +kernel

theorem firstCheck : (Prior.raw fixed.1 2).all (fun r =>
    !Prior.ok 2 r fixed rest || r == single || r == fork) = true := by decide +kernel

def secondCheck (d : Nat) := (Prior.raw fork.1 d).all fun r =>
  !guardAt (r::fork::tip) 1 6 || !Prior.ok d r fork tip ||
    listed (20+d) (-16+5*(r.2:Int)-26*((d:Int)-1)) [r,fork]

theorem light : secondCheck 2 = true := by decide +kernel
theorem heavy : secondCheck 3 = true := by decide +kernel
end Beginnings.Tip210
