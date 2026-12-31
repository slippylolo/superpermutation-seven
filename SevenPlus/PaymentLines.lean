import SevenPlus.PaymentCuts
namespace Seven.Payment
open ClassTree
variable (p : K → Nat)

theorem leastSum (xs : List K) (z : Int) (h : ∀ a ∈ xs, z ≤ weight p a) :
    (xs.length : Int)*z ≤ sum (weight p) xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    rw [cons,show ((a::xs).length : Int) = (xs.length : Int)+1 by simp,Int.add_mul]
    omega

theorem lineAverage (w : List V) (t : Int)
    (six : w.length = 6) (line : newValue p w ≤ t) : 5*value p w ≤ 6*t := by
  have h := leastSum p (w.map cls) (least p (w.map cls)) (by
    intro a ha
    have := leastBound p _ a ha
    unfold weight
    omega)
  rw [List.length_map,six] at h
  unfold newValue value at *
  omega

theorem rowsAverage (ss : Cuts.Strings) (t : Int)
    (test : ∀ w ∈ ss, w.length = 6 ∧ newValue p w ≤ t) :
    5*sum (value p) ss ≤ (ss.length : Int)*(6*t) := by
  induction ss with
  | nil => simp
  | cons w ss ih =>
    obtain ⟨a,b⟩ := test w (by simp)
    have := lineAverage p w t a b
    have := ih (fun s hs => test s (by simp [hs]))
    rw [cons,show ((w::ss).length : Int) = (ss.length : Int)+1 by simp,Int.add_mul]
    omega

theorem fiveRows (w : List V) (ss : Cuts.Strings) (t : Int)
    (count : ss.length = 5) (perm : ss.flatten.Perm w) (cost : cycleCost w = 6)
    (test : ∀ row ∈ ss, row.length = 6 ∧ newValue p row ≤ t) :
    newValue p w ≤ t*cycleCost w := by
  have h := rowsAverage p ss t test
  have eq : value p w = value p ss.flatten := permSum _ (perm.symm.map cls)
  rw [count,←valueFlat,←eq] at h
  rw [newValue,cost]
  omega
end Seven.Payment
