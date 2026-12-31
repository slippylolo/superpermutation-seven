import SevenPlus.ConfigFlip
namespace Seven.Reflection
open ClassTree Prefix

theorem packedSizes (rs : List Row) (pk : packed rs) : Sizes rs := by
  induction rs with
  | nil => simp [Sizes]
  | cons r rs ih =>
    have size := headSize _ _ pk
    have tail : packed rs := by cases rs with
      | nil => trivial
      | cons t ts => exact pk.2.2
    intro u m
    rcases List.mem_cons.mp m with rfl | m
    · exact size
    · exact ih tail u m

private theorem snoc (rs : List Row) (r t : Row) (pk : packed (rs++[r]))
    (sz : sized t) (ok : seam r t = 2 ∨ seam r t = 3) :
    packed (rs ++ [r,t]) := by
  induction rs with
  | nil => exact ⟨pk,ok,sz⟩
  | cons u us ih =>
    cases us with
    | nil => exact ⟨pk.1,pk.2.1,ih pk.2.2⟩
    | cons v vs => exact ⟨pk.1,pk.2.1,ih pk.2.2⟩

theorem packedBack (rs : List Row) (pk : packed rs) : packed (back rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    cases rs with
    | nil => exact pk
    | cons t ts =>
      have sub := ih pk.2.2
      have link := rev_seam r t (headSize _ _ pk.2.2)
      have leg : seam (revRow t) (revRow r) = 2 ∨ seam (revRow t) (revRow r) = 3 := by
        rw [link]; exact pk.2.1
      rw [back_cons] at sub
      have h := snoc (back ts) (revRow t) (revRow r) sub pk.1 leg
      simpa [List.append_assoc] using h

private theorem heavyEnd (rs : List Row) (r t : Row) :
    heavies (rs++[r,t]) = heavies (rs++[r]) + (seam r t - 2) := by
  induction rs with
  | nil => simp [heavies]
  | cons u us ih =>
    cases us <;> simp_all [heavies,Nat.add_assoc]

theorem heavyBack (rs : List Row) (sz : Sizes rs) : heavies (back rs) = heavies rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail : Sizes rs := fun t m => sz t (.tail _ m)
    cases rs with
    | nil => rfl
    | cons t ts =>
      have h := ih tail
      rw [back_cons] at h
      simp only [back_cons,List.append_assoc,List.singleton_append,heavyEnd,h,
        rev_seam r t (tail t (.head _)),heavies]
      omega

theorem unitsBack (rs : List Row) (sz : Sizes rs) : units (back rs) = units rs := by
  simp [units,heavyBack rs sz]

theorem scoreBack (rs : List Row) (sz : Sizes rs) : score (back rs) = score rs := by
  simp [score,unitsBack rs sz,states_back sz]

def initial (rs : List Row) := back (terminal (back rs))

theorem suffix (rs : List Row) : (terminal rs).IsSuffix rs := by
  induction rs with
  | nil => simp [terminal]
  | cons r rs ih =>
    simp only [terminal]
    split
    · exact ⟨[],rfl⟩
    · obtain ⟨xs,eq⟩ := ih; exact ⟨r::xs,by simp [eq]⟩

theorem suffixSize (rs : List Row) (sz : Sizes rs) : Sizes (terminal rs) :=
  fun x h => sz x ((suffix rs).sublist.subset h)

theorem initialSpec (rs : List Row) (sz : Sizes rs) :
    (initial rs).IsPrefix rs ∧ units (initial rs) = units (terminal (back rs)) ∧
      score rs ≤ score (initial rs) := by
  have sizes := suffixSize _ (back_sizes sz)
  obtain ⟨ys,eq⟩ := suffix (back rs)
  refine ⟨⟨back ys,?_⟩,unitsBack _ sizes,?_⟩
  · unfold initial; rw [←back_append,eq,back_back sz]
  · unfold initial; rw [scoreBack _ sizes,←scoreBack _ sz]; exact bestScore _
end Seven.Reflection
