import SevenPlus.RowGeometry
namespace Seven.Prefix
open ClassTree

theorem pathJoin (f : V → V → Nat) (p : List V) (x : V) (tail : List V) :
    path f (p ++ x :: tail) = path f (p ++ [x]) + path f (x :: tail) := by
  induction p with
  | nil => simp [path]
  | cons a as ih => cases as <;> simp_all [path,Nat.add_assoc]

def excess (n : Nat) (x y : V) := delta x y - n

theorem stepDistinct (x : V) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 6) :
    cls (last (x,n)) ≠ cls (rotate x n) := by
  intro eq
  by_cases b : n < 6
  · have := rotateInj x (n-1) n (by omega) b eq; omega
  · have six : n = 6 := by omega
    subst n
    have t : cls (rotate x 5) = cls (rotate x 0) := by simpa [last,rotate_six,rotate_zero] using eq
    have := rotateInj x 5 0 (by decide) (by decide) t; omega

theorem uniqueNext (x : V) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 6) (y : V)
    (h : delta (last (x,n)) y = 1) (ne : cls (last (x,n)) ≠ cls y) :
    y = rotate x n := by
  have nxt : delta (last (x,n)) (rotate x n) = 1 := by
    simpa [last,show n-1+1=n by omega] using rotateNext x (n-1) (by omega)
  have a := asWord_move _ _ ne
  have b := asWord_move _ _ (stepDistinct x n lo hi)
  rw [h] at a
  rw [nxt] at b
  have eq := ((ShortHoles.distance_one _ _ (asWord_nd _)).mp a).trans
    ((ShortHoles.distance_one _ _ (asWord_nd _)).mp b).symm
  apply Subtype.ext
  have e := congrArg ShortHoles.window eq
  rw [asWord_window, asWord_window] at e
  have t := congrArg (List.map (Fin.ofNat 7)) e
  simpa [Function.comp_def] using t

private theorem expand (x : V) (n : Nat) :
    visits (x,n+1) = visits (x,n) ++ [rotate x n] := by
  simp [visits,List.range_succ]

theorem packTail (xs : List V) (x : V) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 6)
    (h : simple cls (visits (x,n) ++ xs))
    (cap : path (excess 3) (visits (x,n) ++ xs) = 0) :
    ∃ k rs, packed ((x,k) :: rs) ∧ states ((x,k) :: rs) = visits (x,n) ++ xs := by
  induction xs generalizing x n with
  | nil => exact ⟨n,[],⟨lo,hi⟩,by simp [states]⟩
  | cons y ys ih =>
    obtain ⟨l,endR⟩ := rear (x,n) lo
    have both := h
    simp only [simple,List.map_append,List.nodup_append] at both
    have outside : ∀ a ∈ visits (x,n), cls a ≠ cls y := by
      intro a ma
      exact both.2.2 _ (List.mem_map.mpr ⟨a,ma,rfl⟩) _ (.head _)
    have ne := outside (last (x,n)) (by simp [endR])
    have pos := positive _ _ (fun same => ne (congrArg cls same))
    by_cases cheap : delta (last (x,n)) y = 1
    · have eq := uniqueNext x n lo hi y cheap ne
      have ok : n+1 ≤ 6 := by
        by_cases six : n = 6
        · obtain ⟨tail,et,_⟩ := endpoints (x,n) lo
          have no := outside x (by simp [et])
          simp [eq,six,rotate_six] at no
        · omega
      have next : visits (x,n+1) ++ ys = visits (x,n) ++ y :: ys := by
        simp [expand,eq,List.append_assoc]
      rw [← next] at cap h ⊢
      exact ih x (n+1) (by omega) ok h cap
    · have cost := cap
      rw [endR,List.append_assoc,List.singleton_append,pathJoin,path] at cost
      have once : visits (y,1) = [y] := by simp [visits,rotate_zero]
      have sp : simple cls (visits (y,1) ++ ys) := by simpa [once,simple] using both.2.1
      have zero : path (excess 3) (visits (y,1) ++ ys) = 0 := by
        simp only [once,List.singleton_append]; omega
      obtain ⟨k,rs,pk,same⟩ := ih y 1 (by decide) (by decide) sp zero
      have d : seam (x,n) (y,k) = 2 ∨ seam (x,n) (y,k) = 3 := by
        simp only [excess] at cost
        change delta (last (x,n)) y = 2 ∨ delta (last (x,n)) y = 3
        omega
      refine ⟨n,(y,k)::rs,⟨⟨lo,hi⟩,d,pk⟩,?_⟩
      rw [once] at same
      simp only [states,List.flatMap_cons] at *
      rw [same]; rfl

theorem packing (q : Config) (cap : path (excess 3) q.p = 0) :
    ∃ rs, packed rs ∧ states rs = q.p := by
  have nd := q.distinct
  cases h : q.p with
  | nil => exact False.elim (q.nonempty h)
  | cons x xs =>
    have eq : visits (x,1) ++ xs = q.p := by simp [visits,rotate_zero,h]
    obtain ⟨k,rs,pk,same⟩ := packTail xs x 1 (by decide) (by decide) (eq.symm ▸ nd) (eq.symm ▸ cap)
    exact ⟨_,pk,same.trans (eq.trans h)⟩
end Seven.Prefix
