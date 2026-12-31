import SevenPlus.Walk

namespace ClassTree
variable {V K : Type} (cls : V → K) (d : V → V → Nat)

theorem sameLength (xs ys : List K) (hx : xs.Nodup) (hy : ys.Nodup)
    (same : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := same y; simp at this
  | cons x xs ih =>
    obtain ⟨l,r,eq⟩ := List.append_of_mem ((same x).mp (.head _))
    have perm : ys.Perm (x :: (l ++ r)) := by rw [eq]; exact List.perm_middle
    have ny := List.nodup_cons.mp (perm.nodup_iff.mp hy)
    have nx := List.nodup_cons.mp hx
    have sub : ∀ a, a ∈ xs ↔ a ∈ l ++ r := by
      intro a
      have h := (same a).trans perm.mem_iff
      grind
    have t := ih _ nx.2 ny.2 sub
    have := perm.length_eq
    simp only [List.length_cons] at *
    omega

def added : List (List V) → Int
  | [] => 0
  | w :: ws => (w.length : Int) - 1 + added ws

theorem countTree (univ : List K) (nd : univ.Nodup) (all : ∀ a, a ∈ univ)
    (ws : List (List V)) (seen : List K) (hs : seen.Nodup)
    (tree : attaches cls (fun a => a ∈ seen) ws) :
    (seen.length : Int) + added ws = univ.length := by
  induction ws generalizing seen with
  | nil =>
    have := sameLength seen univ hs nd (fun a => iff_of_true (tree a) (all a))
    simp [added, this]
  | cons w ws ih =>
    obtain ⟨simpleW, ⟨a, one⟩, _, tail⟩ := tree
    obtain ⟨ha, hw⟩ := (one a).mpr rfl
    obtain ⟨l,r,eq⟩ := List.append_of_mem hw
    have perm : (w.map cls).Perm (a :: (l ++ r)) := by rw [eq]; exact List.perm_middle
    have fresh := List.nodup_cons.mp (perm.nodup_iff.mp simpleW)
    have upd : grow cls (fun b => b ∈ seen) w = (fun b => b ∈ seen ++ (l ++ r)) := by
      funext b
      apply propext
      unfold grow hits
      rw [perm.mem_iff]
      grind
    have next : (seen ++ (l ++ r)).Nodup := by
      refine List.nodup_append.mpr ⟨hs, fresh.2, ?_⟩
      intro b hb c hc same
      subst c
      have inW : hits cls w b := perm.mem_iff.mpr (.tail _ hc)
      have := (one b).mp ⟨hb, inW⟩
      grind
    rw [upd] at tail
    have n := ih _ next tail
    have := perm.length_eq
    simp only [added, List.length_append, List.length_cons, List.length_map] at *
    omega

def cost (p : List V) (ws : List (List V)) : Int :=
  (path d p : Int) - p.length + 2 + tours d ws - added ws

theorem costTree (univ : List K) (nd : univ.Nodup) (all : ∀ a, a ∈ univ)
    (p : List V) (ws : List (List V)) (hs : simple cls p)
    (tree : attaches cls (hits cls p) ws) :
    cost d p ws + univ.length = (path d p : Int) + tours d ws + 2 := by
  have t := countTree cls univ nd all ws (p.map cls) hs tree
  simp only [List.length_map] at t
  unfold cost
  omega

end ClassTree
