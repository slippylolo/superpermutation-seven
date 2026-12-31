import WholeGuard
namespace Seven.PositiveBridge
open WholeGate

theorem guards.discount {W : Int} (h : guards a p V' W)
    (d : V' ≤ U) (gap : W ≤ threshold + 28*(U-V')) : guards a p U threshold := by
  intro j sp light pf one
  rcases h j sp light pf one with low|own
  · left
    have k := Int.mul_le_mul_of_nonneg_right
      (show (28:Int) ≤ cycleCost j - 1 by have := pf.1;omega)
      (show 0 ≤ U - V' by omega)
    rw [Int.mul_comm (cycleCost j - 1),Int.sub_mul] at k
    unfold pressure at low ⊢
    omega
  · exact .inr own

theorem discountVerify (c : Code) (key : c.fixed a) (paid : c.payable = true)
    (d W : Nat) (ok : Strict.verify { c with unit := d } W = true)
    (hw : 0 < W) (dU : d ≤ c.unit)
    (gap : (W:Int) ≤ threshold+28*((c.unit:Int)-d)) : guards a (Dense.price c.p) c.unit threshold := by
  have e := Strict.sound _ hw ok
  have low : guards a (Dense.price c.p) d W :=
    (Toll.proves e (zeroHits c paid key)).guards
  exact low.discount (by omega) gap
end Seven.PositiveBridge
