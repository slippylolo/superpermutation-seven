import PathBellSearch
namespace Seven.Bell
open Sprint WholeGate Slab LongScan SwiftArms

theorem traceSeen (ok : traceFront f len i u gap x n = true) : Seen f i u gap x n := by
  refine ⟨?_,.inr ⟨len,ok⟩⟩
  cases len with
  | zero => cases ok
  | succ d =>
    rw [traceFront] at ok
    apply Classical.byContradiction; intro miss
    have bad : ¬ i < graph.size := by rw [graphSize];exact miss
    simp only [bad,↓reduceDIte,Bool.false_eq_true] at ok

theorem upper (k : Nat) (t : Fast.Table) (mask : Nat) (v : Nat) :
    (ceilings t mask k).read v ≤ (t.m : Int) := by
  induction k with
  | zero => simp [ceilings,cache_eq]
  | succ k ih =>
    simp only [ceilings,cache_eq]
    omega

theorem upperF (c : Code) (k w : Nat) :
    (ceilings (prepared c false) c.mask k).read w ≤ (c.cap:Int) :=
  upper k _ _ _

attribute [local irreducible] graph tolls ranges
set_option maxRecDepth 2048
theorem runOK (c : Code) {gate : Array Int} (valid : validated c gate = true)
    (rel : ∀ u s x n, contains c.mask u →
        (x < base ∨ stop (pack u) s x n 0 = true) → st u s x n 0 = true)
    (h : ∀ w, hf w ≤ (c.cap:Int)) (d : len ≤ 136 - n)
    (ok : run ⟨c.unit,g,tolls c,gate,stop,base⟩ v c.mask x n = true) :
    LongScan.search ⟨prepared c false,hf,g,false,0⟩ (menus (prepared c false) c.mask hf)
      st len v c.mask 0 x n 0 = true := by
  let f : Engine := ⟨c.unit,g,tolls c,gate,stop,base⟩
  have cert : Good f c.cap := by
    simp only [validated,certify,Bool.and_eq_true,List.all_eq_true,List.mem_range,
      decide_eq_true_eq] at valid
    exact ⟨by omega,valid⟩
  change run f v c.mask x n=true at ok
  simp only [run,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  rw [prepared_eq]
  refine winning c f rfl rfl cert rel h d (fun _ e=>e) (ok.1.imp_right Or.inr) ?_
  rcases ok.2 with done|pass
  · exact .inl done
  right
  rw [Int.sub_zero]
  intro j hj
  exact ⟨6,by omega,traceSeen (Fast.all5_ok pass j hj),fun _ le _=>le⟩
end Seven.Bell
