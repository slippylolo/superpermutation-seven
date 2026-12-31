import SevenPlus.RowInfo
import SevenPlus.PaymentCuts
namespace Seven.Dense
open Prefix ClassTree

private theorem pathBlock (e : Encoding) (x : V) (xs : List V) (sp : simple cls (x::xs)) :
    xs.length ≤ path delta (x::xs) ∧ (path delta (x::xs) = xs.length →
      ∀ y ∈ x::xs, e.vid y / 6 = e.vid x / 6) := by
  induction xs generalizing x with
  | nil => simp [path]
  | cons y ys ih =>
    have ne : cls x ≠ cls y := fun eq => (List.nodup_cons.mp sp).1 (by simp [eq])
    have pos := positive x y (fun eq => ne (congrArg cls eq))
    obtain ⟨wt,tail⟩ := ih y (List.nodup_cons.mp sp).2
    simp only [path,List.length_cons]
    refine ⟨by omega,?_⟩
    intro eq z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · rfl
    · rw [tail (by omega) z hm]
      have d : delta x y = 1 := by omega
      rw [uniqueNext x 1 (by decide) (by decide) y
        (by simpa [last,rotate_zero] using d) (by simpa [last,rotate_zero] using ne),
        ← e.turns, Index.turn]
      omega

theorem pureBlock (e : Encoding) (w : List V) (sp : simple cls w) (len : w.length = 6)
    (cost : cycleCost w = 1) : ∃ i < 840, ∀ v ∈ w, e.vid v / 6 = i := by
  cases w with
  | nil => simp at len
  | cons x xs =>
    have ne : cls (finish x xs) ≠ cls x := by
      cases xs with
      | nil => simp at len
      | cons y ys =>
        intro eq
        exact (List.nodup_cons.mp sp).1 (List.mem_map.mpr ⟨_,finish_mem y ys,eq⟩)
    have pos := positive (finish x xs) x (fun eq => ne (congrArg cls eq))
    obtain ⟨wt,tail⟩ := pathBlock e x xs sp
    simp only [cycleCost,tour,via_cost,links_cost,List.length_cons] at cost
    have small := e.small x
    exact ⟨e.vid x / 6, by omega,tail (by omega)⟩

theorem rotateId (e : Encoding) (x : V) (i j : Nat) (id : e.vid x = 6*i) (lt : j < 6) :
    e.vid (rotate x j) = 6*i+j := by
  induction j with
  | zero => simp [rotate_zero,id]
  | succ j ih =>
    have nxt : rotate x (j+1) = rotate (rotate x j) 1 := by
      obtain ⟨a,b,c,d,f,g,hx⟩ := sixLetters x
      have cases' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
      rcases cases' with rfl|rfl|rfl|rfl|rfl <;> simp [rotate,List.rotateLeft,hx]
    rw [nxt, ← e.turns, ih (by omega),Index.turn]
    omega

theorem blockPerm (e : Encoding) (inj : ∀ {x y}, e.vid x = e.vid y → x = y)
    (w : List V) (sp : simple cls w) (len : w.length = 6) (i : Nat)
    (block : ∀ v ∈ w, e.vid v / 6 = i) (x : V) (id : e.vid x = 6*i) :
    w.Perm (visits (x,6)) := by
  have sub : w ⊆ visits (x,6) := by
    intro y hy
    have eq := block y hy
    have lt : e.vid y % 6 < 6 := by omega
    refine List.mem_map.mpr ⟨_,List.mem_range.mpr lt,inj ?_⟩
    rw [rotateId e x i _ id lt]
    omega
  have nd : w.Nodup := (List.pairwise_map.mp sp).imp fun ne eq => ne (congrArg cls eq)
  have other : (visits (x,6)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := 6))
    intro a b ha hb ne eq
    exact ne (rotateInj _ _ _ (List.mem_range.mp ha) (List.mem_range.mp hb) (congrArg cls eq))
  apply (List.perm_ext_iff_of_nodup nd other).mpr
  intro y
  refine ⟨fun h => sub h, fun h => ?_⟩
  apply Classical.byContradiction
  intro no
  have nd' : (y::w).Nodup := List.nodup_cons.mpr ⟨no,nd⟩
  have sub' : y::w ⊆ visits (x,6) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | v
    · exact h
    · exact sub v
  have bad := nd'.length_le_of_subset sub'
  simp [len,visits] at bad

end Seven.Dense
