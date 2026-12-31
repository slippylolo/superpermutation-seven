import SevenPlus.FrontTrace
namespace Seven.RapidTarget
open EndNames EndCost

abbrev Run := Nat → Nat → Nat → Int → Prop

def Step (g : Graph) (run : Run) (k u : Nat) (s : Int) (r : Item) : Prop :=
  u &&& r.mask = 0 → 0 < s+r.value → s+r.value ≤ g.limit ∧
    run k r.next (u ||| r.mask) (s+r.value)

private theorem positive_of (h : Step g J k u s r)
    (sound : ∀ v u s, J k v u s → extend g (ordered g) k v u s = true) :
    EndCost.positive g (extend g (ordered g) k) u s r = true := by
  simp only [EndCost.positive,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  by_cases e : u &&& r.mask=0
  · by_cases a : 0 < s+r.value
    · have z := h e a
      exact .inr ⟨z.1,sound _ _ _ z.2⟩
    · left;left;omega
  · exact .inl (.inr e)

private theorem rises_of (h : ∀ r∈rs,EndCost.positive g next u s r = true) :
    rises g next u s rs = true := by
  induction rs with
  | nil => rfl
  | cons t ts ih =>
    rw [rises]
    split
    · rfl
    · rw [h t (.head _),ih (fun r m=>h r (.tail _ m))];rfl

theorem of_sim (g : Graph) (J : Run) (ok : 0 ≤ g.limit ∧ g.limit ≤ g.unit)
    (entry : ∀ z<30240, Step g J 137 g.fixed 0 (g.rows.read z))
    (more : ∀ k v u s, J (k+1) v u s → ∀ r∈choices g v false, Step g J k u s r) :
    generic g = true := by
  have walk : ∀ k v u s,J k v u s → extend g (ordered g) k v u s=true := by
    intro k; induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro v u s h
      rw [extend]
      apply rises_of
      intro r mem
      simp only [ordered,build_eq,List.mem_mergeSort] at mem
      exact positive_of (more k v u s h r mem) ih
  simp only [generic,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact ⟨ok,fun z m => positive_of (entry z m) (walk 137)⟩

end Seven.RapidTarget
