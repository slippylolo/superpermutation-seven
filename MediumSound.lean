import FerrisProof
import EscapePrice
import Medium
import Shift
import SevenPlus.Required

namespace Seven.PositiveBridge
open WholeGate Cuts

theorem tryEscapeOK (own : List Code) (ok : ∀ k ∈ own, Escape.ownOK k)
    (c : Code) (key : c.fixed a) (paid : c.payable = true)
    (d W : Nat) (seen : tryEscape own c d W = true)
    (hw : 0 < W) (dU : d ≤ c.unit)
    (gap : (W:Int) ≤ threshold+28*((c.unit:Int)-d)) : guards a (Dense.price c.p) c.unit threshold := by
  simp only [tryEscape,Bool.or_eq_true] at seen
  rcases seen with fast | simple | other
  · intro j sp low pf one
    exact (Ferris.checked c a key paid own ok fast j sp low pf one).imp_left (fun z=>by omega)
  · exact discountVerify c key paid d W simple hw dU gap
  have alt : catches a (Dense.price c.p) d W 0 := by
    apply Escape.sound {c with unit := d} hw other (zeroHits c paid key)
    intro m ts mark accept
    obtain ⟨k,h,e⟩ := List.any_eq_true.mp accept
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    rw [e.2] at mark
    exact Escape.ownPrice (ok k h) mark e.1
  exact alt.guards.discount (by omega) gap

theorem mediumProtect {flip : Bool} (c : Code) (P : Rename.Perm) (n : c.pieces = 1)
    (r : (c.rows:Int) = openCost u) (priced : c.payable = true)
    (key : c.fixed ((u.map (Rename.state P)).map (MovePrice.trans x flip)))
    (low : 1 ≤ t) (high : t ≤ 109) (pos : 0 ≤ s) (cap : s ≤ maxReserve c t)
    (valid : ∀ k ∈ own, Escape.ownOK k) (test : mediumTest own c = true) : protects [u] t s := by
  obtain ⟨h,ok⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨num,each⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨w,d,lim⟩ := of_decide_eq_true num
  have b := List.all_eq_true.mp each t (List.mem_range.mpr (by omega))
  have yes := of_decide_eq_true b low (show 0 ≤ maxReserve c t by omega)
  have fee := Int.mul_le_mul_of_nonneg_right cap (show (0:Int) ≤ c.excess by omega)
  have bound : mediumFloor c ≤ margin c t s := by
    unfold gap at yes
    unfold margin
    rw [n,show ((1:Nat):Int)=1 from rfl]
    omega
  apply guardedWhole c [u] P (by simpa [total] using r) n priced (by simpa using key) _ bound
  simpa using tryEscapeOK own valid c key priced _ _ ok w d lim
end Seven.PositiveBridge
