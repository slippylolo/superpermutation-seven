import Std
namespace Seven.Tables

def pieces : Nat → List α → List (List α)
  | 0, xs => [xs]
  | n+1, xs =>
    let k := (xs.length+n+1)/(n+2)
    if xs.length ≤ k then [xs] else xs.take k :: pieces n (xs.drop k)

theorem flatten_pieces (n : Nat) (xs : List α) : (pieces n xs).flatten = xs := by
  induction n generalizing xs with
  | zero => simp [pieces]
  | succ n ih => simp only [pieces]; split <;> simp [ih]

def parallelLists (cs : List α) (f : α → Bool) :=
  ((pieces 23 cs).map (fun rows => Task.spawn (fun _ => rows.all f))).all (fun t => t.get)

theorem checkedLists (cs : List α) (f : α → Bool)
    (ok : parallelLists cs f = true) : cs.all f = true := by
  apply List.all_eq_true.mpr
  intro c hit
  rw [← flatten_pieces 23 cs] at hit
  obtain ⟨rows,h,mem⟩ := List.mem_flatten.mp hit
  have yes : rows.all f = true := List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨rows,h,rfl⟩)
  exact List.all_eq_true.mp yes c mem
end Seven.Tables
