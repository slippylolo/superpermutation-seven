import SevenPlus.Packing
namespace Seven.Prefix
open ClassTree

theorem headSize (r : Row) (rs : List Row) (h : packed (r :: rs)) : sized r := by
  cases rs with
  | nil => exact h
  | cons _ _ => exact h.1

@[simp] theorem states_cons (r : Row) (rs : List Row) :
    states (r :: rs) = visits r ++ states rs := by simp [states]

theorem hitStates (rs : List Row) (r : Row) (mem : r ∈ rs) (c : K) (hit : hits cls (visits r) c) :
    hits cls (states rs) c := by
  obtain ⟨x,h,eq⟩ := List.mem_map.mp hit
  exact List.mem_map.mpr ⟨x,List.mem_flatMap.mpr ⟨r,mem,h⟩,eq⟩

def lawful : List Row → Prop
  | [] => True
  | [r] => sized r
  | r :: t :: ts => sized r ∧ legal r t ∧ lawful (t :: ts)

def losses (q : Config) (l : List V) (rs : List Row) :=
  ∀ t ∈ rs, t.2 = 5 → ∃ z, validOmission q (l ++ z, cls (omitted t))

private theorem compareRows (q : Config) (l : List V) (r t : Row) (rs : List Row)
    (eq : q.p = l ++ visits r ++ states rs) (mem : t ∈ rs)
    (here : r.2 = 5 → validOmission q (l ++ states rs, cls (omitted r)))
    (there : losses q (l ++ visits r) rs) : apart r t := by
  intro c hr ht
  have all := q.distinct
  rw [eq] at all
  simp only [simple,List.map_append,List.nodup_append] at all
  have combine : ∀ b, hits cls q.p b ↔
      hits cls l b ∨ hits cls (visits r) b ∨ hits cls (states rs) b := by
    simp [hits,eq]
  rcases claimCases r c hr with hv | ⟨f,hv⟩
  · rcases claimCases t c ht with hw | ⟨g,hw⟩
    · exact all.2.2 _ (List.mem_append_right _ hv) _ (hitStates _ _ mem _ hw) rfl
    · obtain ⟨z,no,_⟩ := there t mem g
      exact no (hw ▸ (combine c).mpr (.inr (.inl hv)))
  · obtain ⟨no,sep⟩ := here f
    rcases claimCases t c ht with hw | ⟨g,hw⟩
    · exact no (hv ▸ (combine c).mpr (.inr (.inr (hitStates _ _ mem _ hw))))
    · obtain ⟨z,_,other⟩ := there t mem g
      have covers : ∀ b, hits cls q.p b → hits cls (l ++ states rs) b ∨
          hits cls (l ++ visits r ++ z) b := by
        simp only [hits,eq,List.map_append,List.mem_append]; grind
      exact disjointOmissions q _ _ _ _ covers sep other (hv.symm.trans hw)

theorem restrictions (q : Config) (mn : q.minimal) (l : List V) (r : Row) (rs : List Row)
    (pk : packed (r :: rs)) (eq : q.p = l ++ states (r :: rs)) (entry : entrySeam l r.1) :
    lawful (r :: rs) ∧ (r :: rs).Pairwise apart ∧ losses q l (r :: rs) := by
  induction rs generalizing l r with
  | nil =>
    refine ⟨pk,by simp,?_⟩
    intro t mem five
    have : t = r := by simpa using mem
    subst t
    exact ⟨[], omission q mn l [] r five (by simpa [states] using eq) entry
      (by simp [exitSeam])⟩
  | cons t ts ih =>
    obtain ⟨sr,d,pt⟩ := pk
    have st := headSize _ _ pt
    have heavy : 2 ≤ delta (last r) t.1 := by unfold seam at d; omega
    have big : q.p = l ++ visits r ++ states (t :: ts) := by simpa [List.append_assoc] using eq
    have leg := adjacent q mn l (states ts) r t sr st d (by simpa [List.append_assoc] using big)
    have en : entrySeam (l ++ visits r) t.1 := by
      obtain ⟨z,ez⟩ := rear r sr.1
      intro xs x h
      rw [ez,← List.append_assoc] at h
      have a := congrArg List.reverse h
      simp at a
      grind
    have ex : exitSeam (last r) (states (t :: ts)) := by
      obtain ⟨z,ez,_⟩ := endpoints t st.1
      intro y ys h
      simp [ez] at h
      grind
    obtain ⟨law,pair,miss⟩ := ih _ _ pt big en
    have here := fun f => omission q mn l _ r f big entry ex
    refine ⟨⟨sr,leg,law⟩,List.pairwise_cons.mpr ⟨?_,pair⟩,?_⟩
    · intro u hu; exact compareRows q _ _ _ _ big hu here miss
    · intro u hu five
      rcases List.mem_cons.mp hu with same | mem
      · subst u; exact ⟨_,here five⟩
      · obtain ⟨z,h⟩ := miss u mem five
        exact ⟨visits r ++ z, by simpa [List.append_assoc] using h⟩
end Seven.Prefix
