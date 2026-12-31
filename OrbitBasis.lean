import StemData
import OrbitIndex
import Gaps
import ClosingBill
namespace Seven.PositiveBridge.High.Orbit
structure Gravity (xs : Path) : Prop where
  survived : Survives stems xs
  shape : shape xs.length (holes xs)
  cheap : ∀ a u b, xs=a++u++b → size u+gap u.length≤6*u.length

end Seven.PositiveBridge.High.Orbit
