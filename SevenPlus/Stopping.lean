import SevenPlus.LongEnds
namespace Seven.Ends
open Prefix Dense

theorem Extrema.firstMaximum (h : Extrema w p f b t) (e : w = a++s) :
    D a ≤ D p ∧ (D p ≤ D a → p.length ≤ a.length) := by
  rcases List.append_eq_append_iff.mp (h.left.symm.trans e) with
    ⟨u,g,k⟩ | ⟨u,g,k⟩
  · have := h.after u s k
    rw [g,List.length_append,D_append]; omega
  · by_cases nz : u=[]
    · simp [g,nz]
    · have ne : back u ≠ [] := by intro x; have := back_length u; rw [x] at this; exact nz (List.length_eq_zero_iff.mp this.symm)
      have high := h.first _ _ (show back p = back u ++ back a by rw [g,back_append]) ne
      rw [D_back] at high
      rw [g,D_append]; omega

theorem Extrema.lastMinimum (h : Extrema w p f b t) (e : w = a++s) :
    D b ≤ D a ∧ (D a ≤ D b → a.length ≤ b.length) := by
  rcases List.append_eq_append_iff.mp (h.right.symm.trans e) with
    ⟨u,g,k⟩ | ⟨u,g,k⟩
  · by_cases nz : u=[]
    · simp [g,nz]
    · have := h.last _ _ k nz
      rw [g,D_append]; omega
  · have := h.before a u g
    rw [g,List.length_append,D_append]; omega

theorem Extrema.backwardRange (h : Extrema w p f b t) (floor : lower ≤ D w)
    (cap : D p ≤ Q) (e : b = a++s) : lower-D t-Q ≤ D s ∧ D s ≤ 0 := by
  have max := h.firstMaximum (show w = a++(s++t) by rw [h.right,e,List.append_assoc])
  have zero := h.before a s e
  rw [h.right,e,D_append,D_append] at floor
  omega

theorem Extrema.stopping (h : Extrema w p f b t) (longer : p.length ≤ t.length)
    (inner : Extrema t a c l r) :
    b.length + a.length ≤ t.length ∨ ∃ u s, b = u++s ∧ D s ≤ -D a := by
  have hi := (h.firstMaximum (show w = (b++a)++c by rw [h.right,inner.left,List.append_assoc])).1
  rw [D_append] at hi
  rcases List.append_eq_append_iff.mp (h.left.symm.trans h.right) with
    ⟨u,g,k⟩ | ⟨u,g,k⟩
  · refine Or.inr ⟨p,u,g,?_⟩
    rw [g,D_append] at hi
    omega
  · apply Or.inl
    have cmp := (inner.firstMaximum k).2
    rw [g,D_append] at hi
    rw [g,List.length_append] at longer
    omega

end Seven.Ends
