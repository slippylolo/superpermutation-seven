import SevenPlus.EndCap
namespace Seven.EndCost

theorem env_nonneg (h : Nat → Int) (l : List Item) : 0 ≤ envelope h l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons r rs ih => rw [envelope];omega

theorem env_max (h : Nat → Int) (mem : r ∈ l) : r.value + h r.next ≤ envelope h l := by
  induction l with
  | nil => simp at mem
  | cons t ts ih =>
    rw [envelope]
    rcases List.mem_cons.mp mem with rfl|a
    · omega
    · have := ih a;omega

theorem high (check : generic g=true) (small : xs.length ≤ 137)
    (w : within g.fixed u) (way : route g v u xs) (k : Nat) :
    money g xs ≤ (ceilings g k).read v := by
  induction k generalizing xs v u with
  | zero =>
    simp only [ceilings,build_eq]
    simpa using cap check xs small w way (.inl (Int.le_refl 0))
  | succ k ih =>
    have prev := ih small w way
    rw [ceilings,build_eq]
    apply Int.le_min.mpr
    refine ⟨prev,?_⟩
    have base := env_nonneg (ceilings g k).read (choices g v false)
    cases xs with
    | nil => exact base
    | cons a xs =>
      obtain ⟨b,r⟩ := a
      have short : xs.length ≤ 137 := by simp only [List.length_cons] at small;omega
      cases b
      · have tail := ih short (w.more _) way.2.2.2
        have bound := env_max (ceilings g k).read way.1
        change r.value-0+money g xs ≤ _
        omega
      · have sum := first_cap check short w way
        have := (generic_limit check).2
        change r.value-g.unit+money g xs ≤ _
        omega

theorem top_bound (check : generic g=true) (small : xs.length ≤ 137)
    (w : within g.fixed u) (way : route g v u ((b,r)::xs)) (k : Nat) :
    money g ((b,r)::xs) ≤ (step g (ceilings g k).read b r).top := by
  have e := first_cap check small w way
  have rest := high check small (w.more _) way.2.2.2 k
  simp only [step,money,toll]
  omega

theorem ordered_menu (g h v) :
    ((menus g h).read v).Pairwise (fun x y => desc x y=true) := by
  simp only [menus,build_eq]
  apply List.pairwise_mergeSort
  · intro a b c; simp only [desc,decide_eq_true_eq];omega
  · intro a b; simp only [desc,Bool.or_eq_true,decide_eq_true_eq];omega

theorem mem_menu (mem : r ∈ choices g v b) : step g h b r ∈ (menus g h).read v := by
  simp only [menus,build_eq,List.mem_mergeSort,List.mem_append,List.mem_map]
  cases b
  · exact .inl ⟨_,mem,rfl⟩
  · exact .inr ⟨_,mem,rfl⟩
end Seven.EndCost
