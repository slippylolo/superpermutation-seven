import SevenPlus.SlabProof
namespace Seven.Slab
open WholeGate Quick

abbrev neighbors (c : Code) (v k : Nat) :=
  adjacent c (populate c) (memo (successors c (populate c))) v k

theorem inNeighbors (c : Code) (h : live c u z (mk c v k)) (small : z ≤ c.cap)
    (j : w ∈ starts (mk c v k).info.last) (lo : 1 ≤ t) (hi : t ≤ 6)
    (next : live c (u ||| (mk c v k).info.mask) y (mk c w t)) (cap : y ≤ c.cap) :
    mk c w t ∈ neighbors c v k := by
  let r := (mk c v k).info
  have d : r.distinct = true := h.1
  have big : ¬ c.cap + r.pay ≤ c.unit := by have a : c.unit < z+r.pay := h.2.2;omega
  unfold neighbors adjacent
  rw [rows_eq,lookup_eq]
  change mk c w t ∈ if !r.distinct || decide (c.cap+r.pay ≤ c.unit) then [] else _
  simp only [d,big,decide_false,Bool.not_true,Bool.or_false,Bool.false_eq_true,ite_false]
  refine List.mem_filter.mpr ⟨?_,?_⟩
  · simp only [successors,sorted,List.mem_mergeSort,List.mem_flatMap]
    exact ⟨w,j,inRoot t lo hi next cap⟩
  · exact beq_iff_eq.mpr (conflict next.2.1)

theorem orderNeighbors (c : Code) (v k : Nat) : Ordered (neighbors c v k) := by
  unfold neighbors adjacent
  rw [lookup_eq]
  dsimp only
  split
  · exact List.Pairwise.nil
  · exact List.Pairwise.filter _ (order_sorted _)

def Passed (c : Code) (fuel used gas : Nat) (r : Node) : Prop :=
  let z := gas+r.info.pay-c.unit
  z ≤ c.cap ∧ ∀ w ∈ starts r.info.last,
    Fast.scan c.ordinary 0 fuel w (used ||| r.info.mask) z 0 = true

theorem sizes_ok (c : Code) (v u z f k : Nat)
    (ok : ∀ i, 1 ≤ i → i ≤ k → live c u z (mk c v i) → Passed c f u z (mk c v i)) :
    Fast.sizes c.ordinary 0 (Fast.scan c.ordinary 0 f) v u z 0 k = true := by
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

end Seven.Slab
