import SevenPlus.PriceTree
import SevenPlus.Shortlist
namespace Beginnings.Scopes

theorem count_eq (n : Nat) (t : Tree) (h : List Row) :
    (tasks n t h).length = count n t := by
  induction n generalizing t h with
  | zero => rfl
  | succ n ih =>
    cases t with
    | whole => rfl
    | both => rfl
    | forbid _ _ => rfl
    | split stop xs =>
      cases stop <;> simp [tasks,count,List.length_flatMap,ih,Nat.add_comm]

private theorem fromChild (xs : List (Row × Tree)) (r : Row) (n : Nat) (h : List Row)
    (a : Scope) (ha : a ∈ tasks n (nextNode r xs) (r::h)) :
    a ∈ xs.flatMap (fun e => tasks n e.2 (e.1::h)) := by
  induction xs with
  | nil => cases n <;> simp [nextNode,tasks] at ha
  | cons x xs ih =>
    cases x with
    | mk q u =>
      simp only [nextNode] at ha
      simp only [List.flatMap_cons,List.mem_append]
      by_cases e : q = r
      · subst q; exact .inl (by simpa using ha)
      · exact .inr (ih (by simpa [e] using ha))

theorem five_cons (r : Row) (xs : List Row) :
    fiveCount (r::xs) = (if r.2 = 5 then 1 else 0) + fiveCount xs := by
  by_cases h : r.2 = 5 <;> simp [fiveCount,h,Nat.add_comm]

theorem available (n : Nat) (u : Tree) (size f : Nat) (s z : State)
    (hist t : List Row) (tr : Trace s t z) (score : 38 + f + fiveCount t ≤ z.score)
    (cost : 31 ≤ size+t.length+z.heavy)
    (hg : ∀ xs : List Row, xs.IsPrefix (hist.reverse ++ t) → guard xs = true)
    (ok : check n u s size f hist = true) :
    ∃ a ∈ tasks n u hist, a.applies (hist.reverse ++ t) := by
  induction n generalizing s u hist t size f with
  | zero => cases ok
  | succ n ih =>
    have good := hg hist.reverse (List.prefix_append ..)
    cases u with
    | forbid i j => simp [check,guard_at good i j] at ok
    | whole =>
      exact ⟨⟨hist.reverse,.whole⟩,by simp [tasks],List.prefix_append ..,trivial⟩
    | both =>
      cases t with
      | nil => exact ⟨⟨hist.reverse,.stop⟩,by simp [tasks],by simp [Scope.applies]⟩
      | cons a l =>
        exact ⟨⟨hist.reverse,.extend⟩,by simp [tasks],List.prefix_append ..,by simp⟩
    | split stop xs =>
      simp only [check,good,Bool.not_true] at ok
      split at ok
      · cases ok
      · rename_i cond
        cases tr with
        | done =>
          have paid : stop = true := by
            cases stop with
            | true => rfl
            | false => simp [fiveCount] at score; simp at cost; grind
          exact ⟨⟨hist.reverse,.stop⟩,by simp [tasks,paid],by simp [Scope.applies]⟩
        | @more _ d r tail _ mem path =>
          have tested := List.all_eq_true.mp ok (d,r) mem
          have w : 38 + (f+(if r.2 = 5 then 1 else 0)) + fiveCount tail ≤ z.score := by
            rw [five_cons] at score
            omega
          obtain ⟨a,ha,on⟩ := ih _ _ _ _ (r::hist) tail path w
            (by simp at cost;omega) (by simpa [List.append_assoc] using hg) tested
          refine ⟨a,?_,by simpa [List.append_assoc] using on⟩
          simp only [tasks,List.mem_append]
          exact .inr (fromChild xs r n hist a ha)

end Beginnings.Scopes
