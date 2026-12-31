import SevenPlus.SmallOverlap

namespace Seven.Ends
open Prefix Dense

def Long (t : List Row) :=
  21 ≤ t.length ∧ ∃ r a z, t = (r::a)++z ∧ z ≠ [] ∧ (r::a).length = 20 ∧
      Micro.normalized r.1 (r::a) ∈ OpenSearch.leads

structure Alternatives (w z p f b t : List Row) : Prop where
  direction : z=w ∨ z=back w
  valid : Valid z
  sameDrift : D z = D w
  sameLength : z.length = w.length
  cuts : Extrema z p f b t
  longer : p.length ≤ t.length
  cases : Long t ∨ (t.length ≤ 20 ∧ ∃ m, Bridge z p f b t m)

theorem dichotomy (w : List Row) (v : Valid w) (high : 21 ≤ D w)
    (large : 28 ≤ w.length) : ∃ z p f b t, Alternatives w z p f b t := by
  obtain ⟨z,p,f,b,t,dir,ok,d,l,h,c⟩ := orient w v
  refine ⟨z,p,f,b,t,dir,ok,d,l,h,c,?_⟩
  by_cases a : 21 ≤ t.length
  · exact Or.inl ⟨a,longBeginning h ok a⟩
  · exact Or.inr ⟨by omega,separate h ok (by omega) (by omega) (by omega) (by omega)⟩

theorem goodEnds (s : List V) (good : Cuts.good s)
    (high : 0 ≤ Cuts.score s) (large : 28 ≤ openCost s) :
    ∃ w z p f b t, Valid w ∧ states w = s ∧ openCost s = w.length ∧
      D w = Cuts.score s+21 ∧ Alternatives w z p f b t := by
  obtain ⟨w,e,v,c⟩ := packGood good
  have d : D w = Cuts.score s+21 := by
    unfold D Cuts.score Cuts.earning Cuts.charge
    rw [e,c]; omega
  obtain ⟨z,p,f,b,t,a⟩ := dichotomy w v (by omega) (by omega)
  exact ⟨w,z,p,f,b,t,v,e,c,d,a⟩

end Seven.Ends
