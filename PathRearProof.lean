import PathRearSearch
namespace Seven.Rear
open Sprint WholeGate Slab LongScan SwiftArms

theorem traceSeen (ok : traceRear f len i u gap x n = true) : Seen f i u gap x n := by
  refine ⟨?_,.inr ⟨len,ok⟩⟩
  cases len with
  | zero => cases ok
  | succ d =>
    rw [traceRear] at ok
    apply Classical.byContradiction; intro miss
    have bad : ¬ i < graph.size := by rw [graphSize];exact miss
    simp only [bad,↓reduceDIte,Bool.false_eq_true] at ok
set_option maxRecDepth 4096
attribute [local irreducible] tolls ranges graph
theorem runOK (c : Code) (f : Engine)
    (unit : f.u=c.unit) (fee : f.fees=tolls c) (valid : validated c f.gate=true)
    (fl : -2856 ≤ floor)
    (rel : ∀ u s x n y, -2856 ≤ x →
      (x < f.base ∨ f.stop (pack u) s x n 0=true) → st u s x n y=true)
    (cap : ∀ w, hb w ≤ (c.cap:Int)) (d : len ≤ 136-n) (cv : contains c.mask u)
    (ok : run f (pack u) s n = true) :
    scan ⟨prepared c true,hb,f.need,true,floor⟩ st len (Index.reverse 0) u s 0 n 0=true := by
  have cert : Good f c.cap := by
    simp only [validated,certify,Bool.and_eq_true,List.all_eq_true,List.mem_range,
      decide_eq_true_eq] at valid
    simp only [Good,unit,fee]
    exact ⟨by omega,valid⟩
  simp only [run,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  rw [prepared_eq]
  refine win c f unit fee cert fl rel cap d cv (by omega) (ok.1.imp_right Or.inr) ?_
  rcases ok.2 with done|pass
  · exact .inl done
  right
  intro j hj
  exact ⟨6,by omega,traceSeen (Fast.all5_ok pass j hj),fun _ le _=>le⟩
end Seven.Rear
