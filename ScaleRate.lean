import SevenPlus.ExtendGate

namespace Seven.Scale

structure Rate where
  maximum : Nat
  discount : Int → Int → Int → Int
  monotone : ∀ g y c g' y' c', g ≤ g' → y ≤ y' → c ≤ c' →
    discount g y c ≤ discount g' y' c'
  floor : ∀ g y c, 0 ≤ discount g y c
  cap : ∀ g y c, discount g y c ≤ maximum
end Seven.Scale
