import SevenPlus.Chains

namespace Seven
open ClassTree

private theorem directPath (x : V) (xs : List V) (h : simple cls (x::xs)) :
    xs.length ≤ path delta (x::xs) ∧
    (path delta (x::xs) = xs.length →
      asWord (finish x xs) = ShortHoles.iter ShortHoles.tau xs.length (asWord x)) := by
  induction xs generalizing x with
  | nil => simp [path,finish,ShortHoles.iter]
  | cons y ys ih =>
    have ne : cls x ≠ cls y := by
      intro eq
      exact (List.nodup_cons.mp h).1 (by simp [eq])
    have pos := positive x y (fun eq => ne (congrArg cls eq))
    obtain ⟨wt,tail⟩ := ih y (List.nodup_cons.mp h).2
    simp only [path,finish,List.length_cons]
    constructor
    · omega
    intro eq
    have m := asWord_move x y ne
    rw [show delta x y = 1 by omega] at m
    rw [tail (by omega), (ShortHoles.distance_one _ _ (asWord_nd x)).mp m]
    rfl

private theorem period (w : ShortHoles.Word) (nd : (ShortHoles.digits w).Nodup)
    (k : Nat) (hk : k ≤ 5) (hp : ShortHoles.tau (ShortHoles.iter ShortHoles.tau k w) = w) :
    k = 5 := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  cases w
  simp [ShortHoles.digits] at nd
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [ShortHoles.iter,ShortHoles.tau] at hp <;> grind

theorem pureSize (w : List V) (h : simple cls w) (len : 2 ≤ w.length) :
    1 ≤ cycleCost w ∧ (cycleCost w = 1 → w.length = 6) := by
  cases w with
  | nil => simp at len
  | cons x xs =>
    have ne : cls (finish x xs) ≠ cls x := by
      cases xs with
      | nil => simp at len
      | cons y ys =>
        intro eq
        exact (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨_,finish_mem y ys,eq⟩)
    have pos := positive (finish x xs) x (fun eq => ne (congrArg cls eq))
    have size := openBound _ h
    obtain ⟨wt,tail⟩ := directPath x xs h
    simp only [cycleCost,tour,via_cost,links_cost,List.length_cons] at size ⊢
    refine ⟨by omega, ?_⟩
    intro eq
    have m := asWord_move (finish x xs) x ne
    rw [show delta (finish x xs) x = 1 by omega] at m
    have back := (ShortHoles.distance_one _ _ (asWord_nd _)).mp m
    rw [tail (by omega)] at back
    have := period (asWord x) (asWord_nd x) xs.length (by omega) back.symm
    omega

private theorem closeLight (x : V) (xs : List V) (sp : simple cls (x::xs))
    (bad : 11*cycleCost (x::xs) < 2*((x::xs).length : Int)+6) :
    delta (finish x xs) x ≤ 1 := by
  have h := openDensity _ sp
  simp only [cycleCost,tour,via_cost,links_cost] at bad
  omega

private theorem prefixLight (x : V) (xs tail : List V)
    (sp : simple cls (x :: (xs ++ tail)))
    (bad : 11 * cycleCost (x :: (xs ++ tail)) <
      2 * ((x :: (xs ++ tail)).length : Int) + 6) :
    path delta (x :: xs) ≤ xs.length := by
  induction xs generalizing x tail with
  | nil => simp [path]
  | cons y ys ih =>
    let zs := ys ++ tail
    let rotated := y :: (zs ++ [x])
    have perm : rotated.Perm (x :: y :: zs) := by
      change ((y :: zs) ++ [x]).Perm (x :: y :: zs)
      simpa using (List.perm_middle (a := x) (l₁ := y :: zs) (l₂ := []))
    have nd : simple cls rotated := (perm.map cls).nodup_iff.mpr sp
    have len := perm.length_eq
    have same : cycleCost rotated = cycleCost (x :: y :: zs) := by
      unfold cycleCost
      rw [len, show tour delta rotated = tour delta (x :: y :: zs) from turn x y zs]
    have br : 11 * cycleCost rotated < 2 * (rotated.length : Int) + 6 := by
      rw [len, same]; exact bad
    have first := closeLight y (zs ++ [x]) nd br
    rw [finish_last] at first
    simp only [rotated, zs, List.append_assoc] at nd br
    have rest := ih y (tail ++ [x]) nd br
    simp only [path, List.length_cons]
    omega

theorem cycleCases (w : List V) (sp : simple cls w) (len : 2 ≤ w.length) :
    (cycleCost w = 1 ∧ w.length = 6) ∨
    (2 ≤ cycleCost w ∧ 2*(w.length : Int)+6 ≤ 11*cycleCost w) := by
  obtain ⟨lb,pure⟩ := pureSize w sp len
  by_cases p : cycleCost w = 1
  · exact .inl ⟨p,pure p⟩
  refine .inr ⟨by omega,?_⟩
  by_cases bad : 11*cycleCost w < 2*(w.length : Int)+6
  · cases w with
    | nil => simp at len
    | cons x xs =>
      have hb := prefixLight x xs [] (by simpa using sp) (by simpa using bad)
      have hc := closeLight x xs sp bad
      simp only [cycleCost,tour,via_cost,links_cost,List.length_cons] at p lb
      omega
  · omega

end Seven
