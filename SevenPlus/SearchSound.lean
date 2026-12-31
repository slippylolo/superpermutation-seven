import SevenPlus.OpenSearch
namespace Seven.OpenSearch
open ShortHoles

theorem search_sound (ps : List Step) (x : Word) (b : Nat) (seen : List Word)
    (mode : Bool) (d : Int)
    (short : ps.length ≤ 28) (budget : holes ps ≤ b)
    (valid : (trace x ps).Pairwise Apart)
    (fresh : ∀ y ∈ trace x ps, canonical y ∉ seen)
    (rise : mode = true → scoreRise d ps) :
    Micro.tokens x ps ∈ enumerate mode ps.length b d x seen := by
  induction ps generalizing x b seen d with
  | nil => simp [enumerate,Micro.tokens]
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp only [trace,List.pairwise_append] at valid
    have hl := room_lower i.val 6 i.isLt x seen (fun y hy =>
      fresh y (List.mem_append_left _ hy))
    have tf : ∀ y ∈ trace (advance x (i,j)) ps,
        canonical y ∉ (row i.val x).map canonical ++ seen := by
      intro y hy hz
      rcases List.mem_append.mp hz with h | h
      · obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
        exact different (valid.2.2 z hz y hy) eq
      · exact fresh y (List.mem_append_right _ hy) h
    simp only [List.length_cons] at short
    have tail := short_bound ps (advance x (i,j)) (by omega) valid.2.1
    change (5-i.val) + holes ps ≤ b at budget
    have h1 : ¬ (room 6 x seen = 0 ∨ bound ps.length + (6-room 6 x seen) > b) := by omega
    have h2 : ¬ (i.val+1 > room 6 x seen ∨ bound ps.length + (5-i.val) > b ∨
        mode = true ∧ d+4*((i.val+1 : Nat) : Int)-21 ≤ 0) := by
      rintro (h|h|⟨m,h⟩)
      · omega
      · omega
      · have := (rise m).1
        omega
    simp only [List.length_cons,enumerate,ite_eq_right h1,Micro.tokens]
    refine List.mem_flatMap.mpr ⟨i,by simp,?_⟩
    simp only [ite_eq_right h2]
    by_cases endRow : ps.length = 0
    · have : ps = [] := List.length_eq_zero_iff.mp endRow
      simp [this,Micro.tokens]
    · rw [ite_eq_right endRow]
      refine List.mem_flatMap.mpr ⟨j,List.mem_finRange j,?_⟩
      refine List.mem_map.mpr ⟨_,?_,rfl⟩
      exact ih _ _ _ _ (by omega) (by omega) valid.2.1 tf (fun m => (rise m).2)

theorem exact_sound (ps : List Step) (x : Word) (target : Nat) (mode : Bool)
    (h : ps.length ≤ 28) (valid : (trace x ps).Pairwise Apart)
    (earn : 21*ps.length+target ≤ 4*(trace x ps).length)
    (rise : mode = true → scoreRise 0 ps) :
    Micro.tokens unit ps ∈ exactLength mode target ps.length := by
  have count := count_holes ps x
  rw [exactLength,ite_eq_left (show target ≤ 3*ps.length by omega)]
  exact search_sound ps unit _ [] mode 0 h (by omega) (normalize x ps valid) (by simp) rise

end Seven.OpenSearch
