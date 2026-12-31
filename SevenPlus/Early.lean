import SevenPlus.Accounts
import SevenPlus.Payment
namespace Seven.Cuts.Early
open ClassTree

theorem scoreLow (h : Ledger p ws ks ss ps as) (low : discounted p ws ≤ 136) :
    35 ≤ total earning (ks++ss) ∧
    3 + total cycleCost ps + 4*((as.length:Int) - total gain ps) ≤ total score (ks++ss) := by
  have := h.earnings
  have := h.scores
  have := h.nonnegative
  omega

theorem shortProfiles (h : good u) (small : openCost u ≤ 28) :
    earning u ≤ 10 ∧ (openCost u ≤ 20 → earning u ≤ 7 ∧ score u ≤ 7) ∧
    (9 ≤ earning u → 21 ≤ openCost u ∧ 7 ≤ score u) ∧
    (openCost u ≤ 17 → 0 < score u →
       (openCost u = 13 ∧ score u = 2) ∨ (openCost u = 16 ∧ score u = 3)) := by
  obtain ⟨k,c,b,holes,_⟩ := cheapBounds u h.1 h.2.1 h.2.2
  have d := holes (by omega)
  have e : earning u ≤ (k:Int) - 5 - ShortHoles.bound k := by
    unfold earning charge
    omega
  have sc : score u = 4*earning u-(k:Int)-1 := by
    unfold score charge;omega
  have a : earning u ≤ 10 ∧ (k ≤ 20 → earning u ≤ 7 ∧ score u ≤ 7) := by
    unfold ShortHoles.bound at e
    repeat first | omega | split at e
  refine ⟨a.1,by omega,by omega,?_⟩
  intro tiny pos
  have types : k = 13 ∨ k = 16 := by
    unfold ShortHoles.bound at e
    repeat first | omega | split at e
  rcases types with rfl | rfl
  · change earning u ≤ 4 at e
    left; omega
  · change earning u ≤ 5 at e
    right; omega

private theorem boundSum (f : List V → Int) (xs : Strings) (j : Int)
    (h : ∀ u ∈ xs, f u ≤ j) :
    total f xs ≤ (xs.length:Int)*j := by
  induction xs with
  | nil => simp [total]
  | cons u xs ih =>
    have k := h u (.head _)
    have x := ih (fun a m => h a (.tail _ m))
    simp only [total_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem allPositive (xs : Strings) (g : ∀ u ∈ xs, good u)
    (e : 35 ≤ total earning xs) (short : ∀ u ∈ xs, openCost u ≤ 28) :
    4 ≤ xs.length ∧
    (xs.length = 4 → ∃ u ∈ xs, 21 ≤ openCost u ∧ 7 ≤ score u) := by
  have profile := fun u m => shortProfiles (g u m) (short u m)
  have low := boundSum earning xs 10 (fun u m => (profile u m).1)
  refine ⟨by omega,?_⟩
  intro four
  apply Classical.byContradiction
  intro no
  have test : ∀ u ∈ xs, earning u ≤ 8 := by
    intro u m
    by_cases hi : 9 ≤ earning u
    · exact False.elim (no ⟨u,m,(profile u m).2.2.1 hi⟩)
    · omega
  have := boundSum earning xs 8 test
  omega

theorem allowance (xs ys rest : Strings) (perm : xs.Perm (ys ++ rest))
    (h : 3 + s ≤ total score xs) (bound : ∀ u ∈ rest, score u ≤ j) :
    s ≤ total score ys + ((xs.length:Int)-ys.length)*j-3 ∧
    ((∃ u ∈ rest, score u ≤ 0) →
      s ≤ total score ys + ((xs.length:Int)-ys.length-1)*j-3) := by
  have totalEq := Payment.permSum score perm
  change total score xs = total score (ys++rest) at totalEq
  rw [total_append] at totalEq
  have len := perm.length_eq
  rw [List.length_append] at len
  have eq : (xs.length:Int)-ys.length = rest.length := by omega
  rw [eq]
  have all := boundSum score rest j bound
  refine ⟨by omega,?_⟩
  rintro ⟨u,mem,nonpos⟩
  obtain ⟨a,b,split⟩ := List.append_of_mem mem
  have less := boundSum score (a++b) j (fun t h => bound t (by
    rw [split]; simp only [List.mem_append,List.mem_cons] at *; grind))
  have same : (rest.length:Int)-1 = (a++b).length := by simp [split]; omega
  rw [same]
  rw [split,total_append,total_cons] at totalEq
  rw [total_append] at less
  omega

def order (u : List V) := 2*score u + if 21 ≤ openCost u then 1 else 0

private theorem best (u : List V) (xs : Strings) :
    ∃ v ∈ u::xs, ∀ y ∈ u::xs, order y ≤ order v := by
  induction xs generalizing u with
  | nil => exact ⟨u,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨v,h,mx⟩ := ih x
    by_cases k : order u ≤ order v
    · exact ⟨v,.tail _ h,by simpa only [List.forall_mem_cons] using And.intro k mx⟩
    · refine ⟨u,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · omega
      · have := mx y m; omega

theorem selectMax (xs : Strings) (ne : xs ≠ []) :
    ∃ u ∈ xs, (∀ v ∈ xs, score v ≤ score u) ∧
    ((∃ v ∈ xs, 21 ≤ openCost v ∧ 7 ≤ score v) →
      (openCost u ≤ 20 → score u ≤ 7) → 21 ≤ openCost u) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨u,h,sel⟩ := best x xs
    refine ⟨u,h,?_,?_⟩
    · intro v m
      have j := sel v m
      unfold order at j
      split at j <;> split at j <;> omega
    · rintro ⟨v,mem,large,high⟩ small
      have k := sel v mem
      unfold order at k
      simp only [ite_eq_left large] at k
      by_cases le : openCost u ≤ 20
      · have := small le
        split at k <;> omega
      · omega

end Seven.Cuts.Early
