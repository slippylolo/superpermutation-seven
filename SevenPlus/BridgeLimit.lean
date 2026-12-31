import SevenPlus.IntervalTests
namespace Seven.BridgePrice
open Prefix Dense ClassTree Cuts.Early.Interval

private theorem cheapOfZero (x : List V) (h : path (excess 2) x = 0) : cheap x := by
  induction x with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b bs =>
      rw [path,excess] at h
      exact ⟨by omega,ih (by omega)⟩

theorem validGood (h : Valid rs) (nz : rs ≠ []) : Cuts.good (states rs) := by
  have zero : path (excess 2) (states rs) = 0 := by
    induction rs with
    | nil => contradiction
    | cons r rs ih =>
      have sr := h.sizes r (by simp)
      have e : path (excess 2) (visits r) = 0 := by
        simpa using rowWeight (excess 2) 0 (by unfold excess;grind) r sr
      cases rs with
      | nil => simpa [states] using e
      | cons t ts =>
        have wt := ih (Valid.parts (l:=[r]) (r:=t::ts) h).2 (by simp)
        have edge : delta (last r) t.1 = 2 := h.edges [] _ _ _ rfl
        obtain ⟨l,eq⟩ := rear r sr.1
        obtain ⟨u,start,_⟩ := endpoints t (h.sizes t (by simp)).1
        simp only [states_cons,eq,start,List.append_assoc,List.cons_append,List.nil_append] at wt e ⊢
        rw [Prefix.pathJoin _ l,path,wt,e,excess,edge]
  refine ⟨?_,h.simple,cheapOfZero _ zero⟩
  cases rs with
  | nil => contradiction
  | cons r rs =>
    obtain ⟨u,e,_⟩ := endpoints r (h.sizes r (by simp)).1
    simp [states_cons,e]

theorem limit (ok : Prices p a U M) (nn : 0 ≤ M)
    (v : Valid t) (one : atMostOne cls a (states t)) : surplus p U t ≤ M := by
  by_cases e : t = []
  · simpa [e,surplus,states,Payment.value] using nn
  have h := ok.test.2.1 _ (validGood v e) one
  rw [v.cost e] at h
  unfold surplus;omega

theorem intervalLimit (ok : Prices p a U M) (nn : 0 ≤ M) (v : Valid z)
    (one : atMostOne cls a (states z)) (eq : z=l++t++r) : surplus p U t ≤ M := by
  rw [eq] at v one
  apply limit ok nn v.parts.1.parts.2
  have sub : ∀ i, hits cls (states t) i → hits cls (states (l++t++r)) i := by
    simp [hits,states,List.flatMap_append];grind
  exact fun i j a b c d => one i j a (sub i b) c (sub j d)
end Seven.BridgePrice
