import SevenPlus.Normal
import SevenPlus.Chains

namespace Seven
open ClassTree

private theorem as_inj (u v : V) (h : asWord u = asWord v) : u = v := by
  apply Subtype.ext
  have eq := congrArg ShortHoles.window h
  rw [asWord_window, asWord_window] at eq
  have t := congrArg (List.map (Fin.ofNat 7)) eq
  simpa [Function.comp_def] using t

private theorem tau_inj (a b : ShortHoles.Word) (h : ShortHoles.tau a = ShortHoles.tau b) :
    a = b := by
  cases a; cases b; simp [ShortHoles.tau] at h; grind

private theorem cheapTurn (u v : V) (h : cls u ≠ cls v) (d : delta u v = 1) :
    asWord v = ShortHoles.tau (asWord u) := by
  have m := asWord_move u v h
  rw [d] at m
  exact (ShortHoles.distance_one _ _ (asWord_nd u)).mp m

theorem splitPath (l : List V) (x : V) (r : List V) :
    path delta (l ++ x :: r) = path delta (l ++ [x]) + path delta (x :: r) := by
  induction l with
  | nil => simp [path]
  | cons a as ih =>
    cases as <;> simp_all [path,Nat.add_assoc]

theorem splitEnd (x : V) (m r : List V) :
    path delta (x :: (m ++ r)) = path delta (x :: m) + path delta (finish x m :: r) := by
  induction m generalizing x with
  | nil => simp [path,finish]
  | cons y ys ih => simp [path,finish,ih,Nat.add_assoc]

theorem boundaryCost (q : Config) (mn : q.minimal) (l : List V) (a : V) (m r : List V)
    (split : q.p = l ++ (a :: (m ++ r))) (len : 1 ≤ m.length)
    (v : V) (hit : hits cls (a :: m) (cls v)) :
    path delta (l ++ [a]) + path delta (finish a m :: r) <
    path delta (l ++ [v]) + path delta (v :: r) + delta (finish a m) a := by
  have h := detach q mn l (a :: m) r split (by simp; omega) v hit
  rw [split, splitPath l a, splitEnd a, splitPath l v, tour, via_cost, links_cost] at h
  omega

private theorem suffixLink (z v a y : V) (hz : delta z a = 1) (hv : delta v a = 1)
    (h : 0 < delta z y) : delta v y ≤ delta z y := by
  have fz : Fits z.val a.val (delta z a) := search_ok _ _ _
  have fv : Fits v.val a.val (delta v a) := search_ok _ _ _
  have fy : Fits z.val y.val (delta z y) := search_ok _ _ _
  rw [hz] at fz
  rw [hv] at fv
  apply dist_le
  intro i lt
  let j : Fin 6 := ⟨delta z y + i.val - 1, by omega⟩
  have val : 1 + j.val = delta z y + i.val := by dsimp [j]; omega
  have t := (fv j (by omega)).trans (fz j (by omega)).symm
  rw [val] at t
  exact t.trans (fy i lt)

private theorem prefixLink (z v a y : V) (hz : delta z a = 1) (hv : delta z v = 1)
    (h : 0 < delta y a) : delta y v ≤ delta y a := by
  have fa : Fits z.val a.val (delta z a) := search_ok _ _ _
  have fv : Fits z.val v.val (delta z v) := search_ok _ _ _
  have fy : Fits y.val a.val (delta y a) := search_ok _ _ _
  rw [hz] at fa
  rw [hv] at fv
  apply dist_le
  intro i lt
  exact (fy i lt).trans ((fa i (by omega)).symm.trans (fv i (by omega)))

private theorem enterLe (l : List V) (v a : V) (h : ∀ y ∈ l, delta y v ≤ delta y a) :
    path delta (l ++ [v]) ≤ path delta (l ++ [a]) := by
  induction l with
  | nil => simp [path]
  | cons x xs ih =>
    have next := ih (fun y m => h y (.tail _ m))
    have here := h x (.head _)
    cases xs <;> simp_all [path]

private theorem intervalApart (q : Config) (l : List V) (a : V) (m r : List V)
    (split : q.p = l ++ (a :: (m ++ r))) (len : 1 ≤ m.length) (z : V)
    (last : z = finish a m) :
    cls z ≠ cls a ∧ (∀ b ∈ r, z ≠ b) ∧ (∀ b ∈ l, b ≠ a) := by
  have hz : z ∈ m := by
    cases m with
    | nil => simp at len
    | cons x xs => rw [last]; exact finish_mem x xs
  have inM : cls z ∈ m.map cls := List.mem_map.mpr ⟨_,hz,rfl⟩
  have h := q.distinct
  rw [split] at h
  simp only [simple,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at h
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    exact h.2.1.1 (List.mem_append_left _ (eq ▸ inM))
  · intro b mem eq
    exact h.2.1.2.2.2 _ inM _ (List.mem_map.mpr ⟨_,mem,rfl⟩) (congrArg cls eq)
  · intro b mem eq
    exact h.2.2 _ (List.mem_map.mpr ⟨_,mem,rfl⟩) _ (.head _) (congrArg cls eq)

theorem forbidEntry (q : Config) (mn : q.minimal) (l : List V) (y a : V) (m r : List V)
    (split : q.p = (l ++ [y]) ++ (a :: (m ++ r))) (len : 1 ≤ m.length)
    (z : V) (last : z = finish a m) (close : delta z a = 1) :
    ¬ ∃ v, delta v a = 1 ∧ delta y v < delta y a := by
  obtain ⟨diff,adj,_⟩ := intervalApart q _ a m _ split len z last
  rintro ⟨v,hv,better⟩
  have hit : hits cls (a :: m) (cls v) := by
    by_cases eq : cls v = cls a
    · simp [hits,eq]
    · have same : v = z := as_inj v z (tau_inj _ _
        ((cheapTurn v a eq hv).symm.trans (cheapTurn z a diff close)))
      rw [same,last]; exact List.mem_map.mpr ⟨_,finish_mem a m,rfl⟩
  have t := boundaryCost q mn _ a m r split len v hit
  rw [← last,close] at t
  simp only [List.append_assoc,List.singleton_append] at t
  rw [splitPath l y [a], splitPath l y [v]] at t
  simp only [path] at t
  cases r with
  | nil => simp [path] at t; omega
  | cons b bs =>
    have h := suffixLink z v a b close hv (positive _ _ (adj b (.head _)))
    simp only [path] at t
    omega

theorem forbidExit (q : Config) (mn : q.minimal) (l : List V) (a : V) (m : List V)
    (y : V) (r : List V) (split : q.p = l ++ (a :: (m ++ y :: r))) (len : 1 ≤ m.length)
    (z : V) (last : z = finish a m) (close : delta z a = 1) :
    ¬ ∃ v, delta z v = 1 ∧ delta v y < delta z y := by
  obtain ⟨diff,_,adj⟩ := intervalApart q _ a m _ split len z last
  rintro ⟨v,hv,better⟩
  have hit : hits cls (a :: m) (cls v) := by
    by_cases eq : cls z = cls v
    · rw [← eq,last]; exact List.mem_map.mpr ⟨_,finish_mem a m,rfl⟩
    · have same : v = a := as_inj v a
        ((cheapTurn z v eq hv).trans (cheapTurn z a diff close).symm)
      simp [hits,same]
  have h := enterLe l v a (fun b mem => prefixLink z v a b close hv (positive _ _ (adj b mem)))
  have t := boundaryCost q mn l a m _ split len v hit
  rw [← last,close] at t
  simp only [path] at t
  omega

end Seven
