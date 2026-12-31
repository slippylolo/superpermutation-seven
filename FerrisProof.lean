import FerrisTrip
import Tilt
namespace Seven.PositiveBridge.Ferris
open ClassTree Dense Prefix Slab Sprint WholeGate

theorem checked (c : Code) (support : List V) (key : c.fixed support)
    (pay : c.payable = true) (own : List Code) (ownOK : ∀ k ∈ own, Escape.ownOK k)
    (packed : FastSweep.checkCard c own w f d = true) : guards support (price c.p) c.unit w := by
  have ok := FastSweep.implication c packed
  apply Tilt.protect (d:=d) (f:=f)
  intro ts y route sp one pf mean hot
  have lo : 28 ≤ ts.length := by have := pf.1;omega
  have hi : ts.length ≤ 118 := by have := pf.2.1;omega
  have valid := liftValidF c.unit c.cap c.p _ ts (ZeroLoss.routeValid route sp) one (zeroHits c pay key)
  let a := setup c own w f d
  have size := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have unit : (a.unit:Int) = (c.unit:Int)-21*d := by change ((c.unit-21*d:Nat):Int) = _;omega
  have shift : (a.unit:Int)-a.early = discount w f := by
    change ((c.unit-21*d:Nat):Int) - (c.unit-21*d-discount w f:Nat) = _;omega
  have up : ∀ b t, []++ts=b++t → 0 < balance a c f (4*d) b := by
    intro b t cut
    have le : b.length ≤ ts.length := by rw [show ts=b++t from cut,List.length_append];omega
    have h := mean b t cut
    rw [←unit] at h
    change (b.length:Int)*(w+f) ≤ (ts.length:Int)*fuelOf c f (4*d) a.unit b at h
    have := credit ts.length b.length w f _ lo hi le h
    rw [balance,shift];omega
  have each := FastSweep.start a (Bool.and_eq_true_iff.mp ok).2 (Index.vId y) (Index.vId_lt y)
  have eq : a.pay = grid (entry c f (4*d)) := by simp only [a,setup]
  obtain ⟨m,h,found⟩ := routeFound a c f (4*d) eq ts route valid (used:=0) (mask:=0) (z:=0)
    (by simp) (by simp [covered]) (by omega) (by omega) [] (by simp [marked,states]) lo hi up
    (by simp) (by
      intro r rest e
      have rx := valid.1 (liftRow r) (by simp [e])
      refine ⟨720,6,rx.2.2.1,by omega,?_⟩
      simp only [balance,fuelOf,Toll.tally,states,List.flatMap_nil,Payment.value,List.map_nil,
        Payment.nil,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.sub_zero,Int.add_zero,Nat.zero_min]
      exact each)
  exact resolve c ownOK h sp pf hot found
end Seven.PositiveBridge.Ferris
