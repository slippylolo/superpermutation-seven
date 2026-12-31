import SevenPlus.Windows

namespace Seven
open ClassTree

theorem markOnce {α : Type} (xs ys : List α) (nd : xs.Nodup)
    (present : ∀ a ∈ xs, a ∈ ys) : ∃ spare, ys.Perm (xs ++ spare) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, .refl _⟩
  | cons x xs ih =>
    obtain ⟨l,r,eq⟩ := List.append_of_mem (present x (.head _))
    have perm : ys.Perm (x :: (l ++ r)) := by rw [eq]; exact List.perm_middle
    have fresh := List.nodup_cons.mp nd
    have next : ∀ a ∈ xs, a ∈ l ++ r := by
      intro a ha
      have := perm.mem_iff.mp (present a (.tail _ ha))
      grind
    obtain ⟨spare,h⟩ := ih _ fresh.2 next
    exact ⟨spare, perm.trans (.cons x h)⟩

theorem unitWeight (es : List (V × V)) (h : ∀ e ∈ es, delta e.1 e.2 = 1) :
    weight delta es = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have := ih (fun a m => h a (.tail _ m))
    change delta e.1 e.2 + weight delta es = es.length + 1
    rw [h e (.head _), this, Nat.add_comm]

theorem wordTree {K : Type} {cls : V → K} (cat : Catalogue K cls)
    (w : W) (sup : Almanac.IsSuperpermutation 7 w) :
    ∃ p ws, p ≠ [] ∧ simple cls p ∧ attaches cls (hits cls p) ws ∧
      5764 + cost delta p ws ≤ (w.length : Int) := by
  let route := retain (windows w)
  have present : ∀ e ∈ cat.marks, e ∈ edges route := by
    intro e h
    obtain ⟨p,l,nd,a,b⟩ := cat.required e h
    exact edgePresent w sup e p l nd a b
  have units : weight delta cat.marks = 5040 := by
    rw [unitWeight, cat.count]
    intro e h
    obtain ⟨p,l,nd,a,b⟩ := cat.required e h
    unfold delta
    rw [← a, ← b]
    exact mandatory p l nd
  obtain ⟨spare, split⟩ := markOnce _ _ cat.distinct present
  have ne : route ≠ [] := by
    intro nil
    have h := split.length_eq
    simp [nil, edges, cat.count] at h
    omega
  have room : 6 ≤ w.length := by
    by_cases h : w.length < 6
    · simp [route, windows_short w h, retain] at ne
    · omega
  have budget : 6 + path delta route ≤ w.length := by
    have h := path_mono dist triangle (kept (windows w))
    rw [forget] at h
    exact Nat.le_trans (Nat.add_le_add_left h 6) (windows_bound w room)
  cases eq : route with
  | nil => contradiction
  | cons x xs =>
    rw [eq] at split present budget
    have cover : ∀ a, hits cls (x :: xs) a := by
      intro a
      obtain ⟨e,m,id⟩ := cat.covers a
      exact List.mem_map.mpr ⟨_, (links_mem x xs e (present e m)).1, id⟩
    obtain ⟨p,ws,hp,sp,tree,bound⟩ :=
      markedWalk delta cls triangleV x xs cat.marks spare split cat.balance cat.internal cover
    refine ⟨p, ws, hp, sp, tree, ?_⟩
    have count := costTree cls delta cat.univ cat.nodup cat.full p ws sp tree
    rw [cat.size] at count
    omega

end Seven
