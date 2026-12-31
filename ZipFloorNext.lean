import ZipFloorShape
namespace Seven.PositiveBridge.High.Floor
open WholeGate Slab Quick

def mk (c : Code) (v k : Nat) :=
  let h := (raised c).get v k
  Node.mk v k h (pack h.mask)

theorem rowInfo (c : Code) (v k : Nat) : (mk c v k).info=info c v k := by
  rw [info_eq];rfl

def Passed (c : Code) (fuel used gas : Nat) (r : Node) : Prop :=
  let z := gas+r.info.pay-c.unit
  z ≤ c.cap ∧ ∀ w ∈ starts r.info.last,
    Fast.scan (raised c) 0 fuel w (used ||| r.info.mask) z 0 = true

theorem sizes_ok (c : Code) (v u z f k : Nat)
    (ok : ∀ i, 1 ≤ i → i ≤ k → live c u z (mk c v i) → Passed c f u z (mk c v i)) :
    Fast.sizes (raised c) 0 (Fast.scan (raised c) 0 f) v u z 0 k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fast.sizes]
    let r := (mk c v (k+1)).info
    change (if z+r.pay ≤ c.unit then true else _) = true
    split
    next => rfl
    next high =>
      rw [Bool.and_eq_true]
      refine ⟨?_,ih (fun i l h => ok i l (by omega))⟩
      simp only [Fast.step,Fast.allow,Fast.finish,Fast.height,ite_true,Bool.not_true,Bool.or_false]
      split
      next => rfl
      next valid =>
        have live' : live c u z (mk c v (k+1)) := by
          change r.distinct = true ∧ u &&& r.mask = 0 ∧ c.unit < z+r.pay
          change ¬ (!r.distinct || u &&& r.mask != 0) = true at valid
          simp at valid
          exact ⟨valid.1,valid.2,by omega⟩
        obtain ⟨cap,succs⟩ := ok (k+1) (by omega) (by omega) live'
        change (if decide (z+r.pay-c.unit>c.cap) then false else _) = true
        change z+r.pay-c.unit ≤ c.cap at cap
        simp only [decide_eq_true_eq,ite_eq_right (Nat.not_lt.mpr cap),Fast.all5,Bool.and_eq_true]
        simp only [starts,targets_eq,five,List.mem_cons,List.mem_nil_iff,or_false] at succs
        exact ⟨⟨⟨⟨succs _ (.inl rfl),succs _ (.inr (.inl rfl))⟩,
          succs _ (.inr (.inr (.inl rfl)))⟩,succs _ (.inr (.inr (.inr (.inl rfl))))⟩,
          succs _ (.inr (.inr (.inr (.inr rfl))))⟩

end Seven.PositiveBridge.High.Floor
