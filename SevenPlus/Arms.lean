import SevenPlus.Drift
import SevenPlus.DFS

namespace Seven.Dense
open Prefix

variable (F : Row → Fast.Row) (same : ∀ r, (F r).2 = r.2)

include same in
theorem forwardDrift (rs : List Row) (d : Nat)
    (pos : ∀ l r, rs = l++r → l ≠ [] → 0 < (d:Int) + D l)
    (high : 16 ≤ (d:Int) + D rs) : Fast.drift 2 d (rs.map F) := by
  induction rs generalizing d with
  | nil => simp [Fast.drift,Fast.finish]; simp at high; omega
  | cons x xs ih =>
    have first := pos [x] xs rfl (by simp)
    rw [D_cons,D_nil] at first
    change Fast.allow 2 d (F x).2 = true ∧ Fast.drift 2 (Fast.height 2 d (F x).2) (xs.map F)
    rw [same x]
    have ht : (Fast.height 2 d x.2 : Int) = (d:Int)+3*x.2-16 := by
      simp [Fast.height]; omega
    constructor
    · simp [Fast.allow]; omega
    apply ih
    · intro l r e _
      have h := pos (x::l) r (by simp [e]) (by simp)
      rw [D_cons] at h
      omega
    · rw [D_cons] at high
      omega

include same in
theorem backwardDrift (rs : List Row) (d : Nat)
    (neg : ∀ l r, rs = l++r → D l ≤ (d:Int)) : Fast.drift 1 d (rs.map F) := by
  induction rs generalizing d with
  | nil => simp [Fast.drift,Fast.finish]
  | cons x xs ih =>
    have first := neg [x] xs rfl
    rw [D_cons,D_nil] at first
    change Fast.allow 1 d (F x).2 = true ∧ Fast.drift 1 (Fast.height 1 d (F x).2) (xs.map F)
    rw [same x]
    have ht : (Fast.height 1 d x.2 : Int) = (d:Int)+16-3*x.2 := by
      simp [Fast.height]; omega
    constructor
    · simp [Fast.allow]; omega
    apply ih
    intro l r e
    have h := neg (x::l) r (by simp [e])
    rw [D_cons] at h
    omega

include same in
theorem Split.drift (h : Split s l r) :
    Fast.drift 2 0 (r.map F) ∧ Fast.drift 1 0 ((back l).map F) := by
  refine ⟨forwardDrift F same _ _ ?_ (by simpa using h.reaches),
    backwardDrift F same _ _ h.falling⟩
  intro a b e nz
  simpa using h.rising a b e nz

include same in
theorem Split.continuation (h : Split s l (a++b)) (nz : a ≠ []) :
    0 < D a ∧ Fast.drift 2 (D a).toNat (b.map F) := by
  have first := h.rising a b rfl nz
  have reach := h.reaches
  rw [D_append] at reach
  refine ⟨first,forwardDrift F same _ _ ?_ (by omega)⟩
  intro u v eq _
  have pos := h.rising (a++u) v (by simp [eq,List.append_assoc]) (by simp [nz])
  rw [D_append] at pos
  omega

end Seven.Dense
