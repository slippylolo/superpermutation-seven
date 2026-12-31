import Strict
import WalkSound
import SevenPlus.QuickProof
namespace Seven.PositiveBridge.Strict
open WholeGate Quick
variable {W : Nat}

theorem clearLimit (h : clear W i v n b g) : Toll.clear W i v n b g := by
  unfold clear Toll.clear profile at *
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] at *
  grind

private theorem positive {n : Nat} (h : Toll.rises W (n+1) z = true) (hw : 0 < W) : 0 < z := by
  have := (of_decide_eq_true h).1
  have p : 0 < (W:Int)*((n+1:Nat):Int) := Int.mul_pos (by omega) (by omega)
  omega

theorem advanceLimit (c : Code) (hw : 0 < W) (i f v u n b g k : Nat)
    (ok : move c W (populate c) i f v u n b g k = true)
    (fuel : Nat) (size : n+fuel+1 = 118) (j : Nat) (pos : 0 < j) (le : j ≤ k) :
    Toll.advance (Toll.actual c.unit c.p) (Toll.actual c.unit c.p) W (Toll.walk (Toll.actual c.unit c.p) (Toll.actual c.unit c.p) W W i fuel)
      v u n b g g j = true := by
  induction f generalizing v u n b g k fuel j with
  | zero => contradiction
  | succ f ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [move,show atRow c (populate c) = (Toll.actual c.unit c.p).get from rows_eq c,targets_eq] at ok
      by_cases low : g+((Toll.actual c.unit c.p).get v (k+1)).pay ≤ c.unit
      · have small := Dense.Encoding.monotone Index.cls c.p v j (k+1) le
        change ((Toll.actual c.unit c.p).get v j).pay ≤ ((Toll.actual c.unit c.p).get v (k+1)).pay at small
        have no : Toll.rises W (n+1) ((g:Int)+((Toll.actual c.unit c.p).get v j).pay-(Toll.actual c.unit c.p).unit) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have := positive h hw
          have eq : (Toll.actual c.unit c.p).unit = c.unit := rfl
          omega
        simp [Toll.advance,no]
      · simp only [ite_eq_right low,Bool.and_eq_true] at ok
        by_cases top : j = k+1
        · subst j
          let r := (Toll.actual c.unit c.p).get v (k+1)
          let z := g+r.pay-c.unit
          let fit := fun a => clear W i a (n+1) (b+(k+1)) z &&
            (n+1 == 118 || move c W (populate c) i f a (u ||| r.mask) (n+1) (b+(k+1)) z 6)
          have first : (!r.distinct || u &&& r.mask != 0 || Fast.all5 (fun l => fit ((Toll.actual c.unit c.p).next r.last l))) = true :=
            ok.1
          have go (a : Nat) (hh : fit a = true) : Toll.walk (Toll.actual c.unit c.p) (Toll.actual c.unit c.p) W W i fuel
              a (u ||| r.mask) (n+1) (b+(k+1)) z z = true := by
            obtain ⟨small,big⟩ := Bool.and_eq_true_iff.mp hh
            cases fuel with
            | zero => exact clearLimit small
            | succ s =>
              have again : move c W (populate c) i f a (u ||| r.mask) (n+1) (b+(k+1)) z 6 = true := by
                simpa [show n ≠ 117 by omega] using big
              rw [Toll.walk,Bool.and_eq_true]
              refine ⟨clearLimit small,List.all_eq_true.mpr ?_⟩
              intro t m
              have := List.mem_range.mp m
              exact ih _ _ _ _ _ _ again s (by omega) (t+1) (by omega) (by omega)
          have conv : (z:Int) = (g:Int)+r.pay-(Toll.actual c.unit c.p).unit := by
            change ((g+r.pay-c.unit:Nat):Int) = (g:Int)+r.pay-c.unit
            change ¬g+r.pay ≤ c.unit at low
            omega
          unfold Toll.advance
          change (!Toll.rises _ _ _ || !r.distinct || u &&& r.mask != 0 || _) = true
          simp only [Bool.or_eq_true] at first ⊢
          rcases first with (bad | bad)|calls
          · exact Or.inl (.inl (.inr bad))
          · exact Or.inl (.inr bad)
          · right
            rw [←conv]
            simp only [Fast.all5,Bool.and_eq_true] at calls ⊢
            exact ⟨⟨⟨⟨go _ calls.1.1.1.1,go _ calls.1.1.1.2⟩,go _ calls.1.1.2⟩,go _ calls.1.2⟩,go _ calls.2⟩
        · exact ih _ _ _ _ _ _ ok.2 fuel size j pos (by omega)

theorem sound (c : Code) (hw : 0 < W) (seen : verify c W = true) :
    Toll.verify c.unit c.p W 0 = true := by
  have flat : (fun i => max (c.p i) 0) = c.p := by funext i;simp
  simp only [Toll.verify,Sole.stored_eq,Int.natCast_zero,Int.add_zero,flat,List.all_eq_true]
  intro i m
  have yes := List.all_eq_true.mp seen i m
  change (Toll.clear _ _ _ _ _ _ && (List.range 6).all _) = true
  rw [Bool.and_eq_true]
  refine ⟨by simp [Toll.clear,profile],List.all_eq_true.mpr ?_⟩
  intro k h
  have := List.mem_range.mp h
  exact advanceLimit c hw i 720 i 0 0 0 0 6 yes 117 rfl (k+1) (by omega) (by omega)
end Seven.PositiveBridge.Strict
