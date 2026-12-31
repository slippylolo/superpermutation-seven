import SevenPlus.LongInputs
import SevenPlus.LongTask

namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

theorem Dmax (rs : List Row) (v : Valid rs) : Ends.D rs ≤ 3*(rs.length:Int) := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have a := (v.sizes r (by simp)).2
    have b := ih (Valid.parts (l:=[r]) (r:=rs) v).2
    rw [Ends.D_cons,List.length_cons]
    omega

theorem bounds (v : Case k z l f b t) :
    (k=1 ∨ k=2) ∧ minD k ≤ Ends.D z ∧ (k=1 → 40 ≤ z.length ∧ 160 ≤ Ends.D z+z.length) := by
  have hi := Dmax z v.valid
  rcases v.mode with ⟨rfl,h,d⟩|⟨rfl,h⟩
  · refine ⟨.inl rfl,h,?_⟩
    unfold Ends.D at *
    omega
  · exact ⟨.inr rfl,h,by omega⟩

theorem signs (ready : Lead.Ready rec b a e) (v : Case k z l f b (a++e))
    (h : rec.mode=3 → Ends.D l ≤ H) :
    (∀ p u, e=p++u → p≠[] → 0<rec.drift+Ends.D p) ∧
    (∀ p u, back b=p++u → -2856≤Ends.D p ∧ lo (task rec H) k ≤ Ends.D p ∧ Ends.D p≤0) := by
  constructor
  · intro p u eq ne
    have d := v.cuts.last (a++p) u (by simp [eq,List.append_assoc]) (by simp [ne])
    rw [Ends.D_append,ready.drift] at d
    exact d
  · intro p u eq
    have vb : Valid b := (v.cuts.right ▸ v.valid).parts.1
    have spl : b = back u ++ back p := by rw [←back_append,←eq,back_back vb.sizes]
    have neg := v.cuts.before _ _ spl
    rw [Ends.D_back] at neg
    have len := v.hi
    rw [v.cuts.right,spl] at len
    simp only [List.length_append,back_length] at len
    have bot : -2856 ≤ Ends.D p := by unfold Ends.D;omega
    refine ⟨bot,?_,neg⟩
    unfold lo task
    by_cases top : rec.mode=3
    · have ee : e=[] := by rcases ready.scope with a|a <;> grind
      have low := (v.cuts.backwardRange (bounds v).2.1 (h top) spl).1
      simpa [top,ee,Ends.D_back,ready.drift] using low
    · simpa [top] using bot

theorem stopRegion (ready : Lead.Ready rec b a e)
    (len : c.rows=rec.size) (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (low : lower 0 0 Y (back b)) :
    let n := c.rows+e.length
    let D := rec.drift+Ends.D e
    ¬(n<21 ∨ D < minD k ∨ (k=1 ∧ D+136<160)) ∧
    leftStop c (task rec H) k D U s (Ends.D b) (n+b.length) Y≠true := by
  have n := ready.rows
  have d := ready.drift
  obtain ⟨_,floor,gain⟩ := bounds v
  have hi := v.hi
  have nz := v.lo
  have neg := v.cuts.before [] b rfl
  rw [v.cuts.right] at floor gain hi nz
  simp only [List.length_append,Ends.D_append] at floor gain hi nz large
  have top : rec.mode=3 → c.rows+e.length+b.length+rec.pos ≤ 2*c.rows ∨ Y ≤ -(rec.crest:Int) := by
    intro mode
    rcases ready.scope with no|⟨ee,no|⟨_,top⟩⟩
    · omega
    · omega
    rcases top with h|⟨u,p,eq,le⟩
    · left; rw [ee,List.length_nil]; omega
    right
    by_cases em : back p=[]
    · have zero := Ends.D_back p
      rw [em,show Ends.D []=0 from rfl] at zero
      have := low.1;omega
    · have := low.2 _ _ (show back b = back p ++ back u by rw [eq,back_append]) em
      rw [Ends.D_back] at this
      omega
  constructor
  · by_cases solo : k=1 <;> omega
  · intro bad
    unfold leftStop at bad
    have h := of_decide_eq_true bad
    dsimp only [task] at h
    by_cases mode : rec.mode=3 <;> by_cases solo : k=1 <;> omega
end Seven.LongScan
