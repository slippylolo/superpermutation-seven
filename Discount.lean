import ScaleForecast

namespace Seven.Discount

structure Table where
  rate : Nat
  start : Nat
  bonus : Nat
  time : Nat
  scale : Nat
  valley : Nat
  low : Nat
  high : Nat
  gate : Nat
  earn : Nat
  step : Nat
  ceiling : Nat
  maximum : Nat
deriving Inhabited

def span (n : Int) (lo width : Nat) := min width (n.toNat - lo)

def Table.linear (u : Table) (c : Int) :=
  u.rate * span c u.start 80 + u.bonus * span c u.time u.scale / u.scale

def Table.lift (u : Table) (g y : Int) : Nat :=
  if g < u.gate then
    if y ≤ 0 then 0 else min u.low (u.earn + u.high) + u.valley
  else
    u.earn + u.step * span g u.gate u.ceiling +
      if y ≤ 0 then 0 else u.high + u.valley

def Table.value (u : Table) (g y c : Int) : Int :=
  (min u.maximum (u.linear c + u.lift g y) : Nat)

private theorem span_mono (a : c ≤ d) (t n : Nat) : span c t n ≤ span d t n := by
  unfold span
  omega

private theorem Table.linear_mono (u : Table) (a : c ≤ d) : u.linear c ≤ u.linear d := by
  have x := Nat.mul_le_mul_left u.rate (span_mono a u.start 80)
  have k := Nat.mul_le_mul_left u.bonus (span_mono a u.time u.scale)
  have z := Nat.div_le_div_right (c:=u.scale) k
  unfold linear
  omega

private theorem Table.lift_mono (u : Table) (a : g ≤ g') (b : y ≤ y') :
    u.lift g y ≤ u.lift g' y' := by
  have k := Nat.mul_le_mul_left u.step (span_mono a u.gate u.ceiling)
  unfold lift
  repeat' first | omega | split

def Table.schedule (u : Table) : Scale.Rate where
  maximum := u.maximum
  discount := u.value
  monotone _ _ _ _ _ _ a b c := by
    have := u.linear_mono c
    have := u.lift_mono a b
    unfold Table.value
    omega
  floor _ _ _ := by unfold Table.value;omega
  cap _ _ _ := by unfold Table.value;omega
end Seven.Discount
