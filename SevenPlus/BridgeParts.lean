import SevenPlus.LongEnds
namespace Seven.Ends
open Dense Prefix ClassTree

def differentParts (p q : List Row) :=
  ∀ x ∈ states p, ∀ y ∈ states q, cls x ≠ cls y

theorem distinctParts (v : Valid (p++q)) : differentParts p q := by
  have ok := v.simple
  change ((states (p++q)).map cls).Pairwise (· ≠ ·) at ok
  simp only [states,List.flatMap_append,List.map_append,List.pairwise_append] at ok
  intro x hx y hy
  exact ok.2.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩) _ (List.mem_map.mpr ⟨y,hy,rfl⟩)

theorem Bridge.parts (m : Bridge w p f b t mid) (h : Extrema w p f b t) (v : Valid w) :
    w = p++mid++t ∧ Valid p ∧ Valid mid ∧ Valid t ∧ openCost (states mid) = mid.length ∧
    differentParts p mid ∧ differentParts p t ∧ differentParts mid t := by
  have eq : w = p++mid++t := by rw [h.right,m.splitB]
  have vl := (eq ▸ v).parts.1
  have vr := (h.left ▸ v).parts.2
  rw [m.splitF] at vr
  refine ⟨eq,vl.parts.1,vl.parts.2,vr.parts.2,vl.parts.2.cost m.nonempty,
          distinctParts vl,?_,distinctParts vr⟩
  intro x hx y hy
  apply distinctParts (eq ▸ v) x _ y hy
  simp only [states,List.flatMap_append]
  exact List.mem_append_left _ hx

theorem Bridge.joins (m : Bridge w p f b t mid) (h : Extrema w p f b t) (v : Valid w)
    (a : p = l++[r]) (b₁ : mid = i::xs) (b₂ : mid = ys++[j]) (c : t = s::u) :
    seam r i = 2 ∧ seam j s = 2 := by
  constructor
  · apply v.edges l r i (xs++t)
    simp [h.right,m.splitB,a,b₁,List.append_assoc]
  · apply v.edges (p++ys) j s u
    simp [h.right,m.splitB,b₂,c,List.append_assoc]

theorem Bridge.range (m : Bridge w p f b t mid) (hi : threshold ≤ D w)
    (e : mid = a++z) :
    threshold-D p-D t ≤ D a ∧ D a ≤ 0 ∧ threshold-D p-D t ≤ D z ∧ D z ≤ 0 := by
  have top := m.forward a z e
  have low := m.reverse a z e
  have drift := m.drift
  rw [e,D_append] at drift
  omega

end Seven.Ends
