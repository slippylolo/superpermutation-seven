import ScaleRate
namespace Seven.Scale

structure Scheme where
  gate : Nat
  earn : Nat
  bonus : Nat
  increment : Nat
  rate : Nat
  ceiling : Nat

def Scheme.base (u : Scheme) (c : Int) :=
  (u.rate:Int) * max 0 (min 80 (c-10))

def Scheme.lift (u : Scheme) (g y : Int) :=
  if (u.gate:Int) ≤ g then
    (u.earn:Int) + (u.bonus:Int) * max 0 (min y 1) +
      (u.increment:Int) * max 0 (min 14 (g-u.gate))
  else 0

private theorem base_floor (u : Scheme) (c : Int) : 0 ≤ u.base c :=
  Int.mul_nonneg (by omega) (by omega)
private theorem lift_floor (u : Scheme) (g y : Int) : 0 ≤ u.lift g y := by
  have h : 0 ≤ (u.bonus:Int) * max 0 (min y 1) := Int.mul_nonneg (by omega) (by omega)
  have i : 0 ≤ (u.increment:Int) * max 0 (min 14 (g-u.gate)) :=
    Int.mul_nonneg (by omega) (by omega)
  unfold Scheme.lift
  split <;> omega

private theorem base_inc (u : Scheme) (h : c≤c') : u.base c ≤ u.base c' :=
  Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
private theorem lift_inc (u : Scheme) (a : g≤g') (b : y≤y') : u.lift g y ≤ u.lift g' y' := by
  have h : (u.bonus:Int) * max 0 (min y 1) ≤ (u.bonus:Int) * max 0 (min y' 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have z : (u.increment:Int) * max 0 (min 14 (g-u.gate)) ≤
      (u.increment:Int) * max 0 (min 14 (g'-u.gate)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  by_cases hit : (u.gate:Int) ≤ g
  · rw [Scheme.lift, Scheme.lift, ite_eq_left hit, ite_eq_left (by omega)]
    omega
  · rw [Scheme.lift, ite_eq_right hit]
    exact lift_floor u _ _

def Scheme.schedule (u : Scheme) : Rate where
  maximum := u.ceiling
  discount g y c := min u.ceiling (u.base c + u.lift g y)
  monotone _ _ _ _ _ _ a b e := by have := base_inc u e;have := lift_inc u a b;omega
  floor g y c := by have := base_floor u c;have := lift_floor u g y;omega
  cap _ _ _ := by omega
end Seven.Scale
