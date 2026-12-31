import SevenPlus.RowFlip

namespace Seven.Reflection
open ClassTree Prefix

theorem lastMinimum (rs s : List Row) (hs : s.IsSuffix rs) :
    score s ≤ score (terminal rs) ∧
      (score (terminal rs) ≤ score s → (terminal rs).length ≤ s.length) := by
  induction rs with
  | nil => simp at hs; simp [hs,terminal]
  | cons r rs ih =>
    obtain ⟨l,eq⟩ := hs
    cases l with
    | nil =>
      simp at eq; subst s
      exact ⟨bestScore _,fun _ => (suffix _).length_le⟩
    | cons u us =>
      have tail : us ++ s = rs := by grind
      have t := ih ⟨us,tail⟩
      simp only [terminal]
      split <;> omega

theorem firstMaximum (rs s : List Row) (sz : Sizes rs) (hs : s.IsPrefix rs) :
    score s ≤ score (initial rs) ∧
      (score (initial rs) ≤ score s → (initial rs).length ≤ s.length) := by
  have ssz : Sizes s := fun r h => sz r (hs.sublist.subset h)
  obtain ⟨tail,eq⟩ := hs
  have hb : (back s).IsSuffix (back rs) := ⟨back tail,by rw [←back_append,eq]⟩
  have h := lastMinimum _ _ hb
  simpa only [initial,back_length,scoreBack s ssz,scoreBack _ (suffixSize _ (back_sizes sz))]
    using h

def longer (rs : List Row) := units (initial rs) ≤ units (terminal rs)

theorem orient (q : Config) (rs : List Row) (pk : packed rs) (eq : states rs = q.p) :
    ∃ x us, ((x = q ∧ us = rs) ∨ (x = swap q ∧ us = back rs)) ∧
      packed us ∧ states us = x.p ∧ longer us := by
  have sz := packedSizes _ pk
  by_cases h : longer rs
  · exact ⟨q,rs,.inl ⟨rfl,rfl⟩,pk,eq,h⟩
  have left := (initialSpec _ sz).2.1
  have right := (initialSpec _ (back_sizes sz)).2.1
  rw [back_back sz] at right
  refine ⟨swap q,back rs,.inr ⟨rfl,rfl⟩,packedBack _ pk,?_,?_⟩
  · rw [states_back sz,eq]; rfl
  · unfold longer at *; omega

theorem extremalOrientation (q : Config) (mn : q.minimal)
    (lo : 137 ≤ Cuts.discounted q.p q.ws) (hi : q.cost ≤ 137)
    (np : ∀ w ∈ q.ws, Cuts.gain w ≤ 0) :
    ∃ x : Config, (x = q ∨ x = swap q) ∧ x.minimal ∧ x.cost = q.cost ∧
      x.p.length = q.p.length ∧ nonpureSize x = nonpureSize q ∧
      137 ≤ Cuts.discounted x.p x.ws ∧ (∀ w ∈ x.ws, Cuts.gain w ≤ 0) ∧
      ∃ rs, packed rs ∧ states rs = x.p ∧ lawful rs ∧ rs.Pairwise apart ∧
        longer rs ∧ 38 ≤ score rs ∧ heavies rs ≤ 12 := by
  obtain ⟨cap,_,_⟩ := Cuts.extremal q.nonempty q.distinct q.tree lo hi np
  obtain ⟨vs,pk,eq⟩ := packing q cap
  obtain ⟨x,rs,which,pack,same,dir⟩ := orient q vs pk eq
  have side : x = q ∨ x = swap q := which.imp And.left And.left
  have invariants : x.minimal ∧ x.cost = q.cost ∧ x.p.length = q.p.length ∧
      nonpureSize x = nonpureSize q ∧ 137 ≤ Cuts.discounted x.p x.ws ∧
      (∀ w ∈ x.ws, Cuts.gain w ≤ 0) := by
    rcases side with a | a
    · rw [a]; exact ⟨mn,rfl,rfl,rfl,lo,np⟩
    · rw [a]; exact ⟨min_swap q mn,cost_swap q,size_swap q,nonpure_swap q,
        by rw [discount_swap]; exact lo,noPositive_swap q np⟩
  obtain ⟨m,c,n,f,d,g⟩ := invariants
  refine ⟨x,side,m,c,n,f,d,g,rs,pack,same,?_⟩
  have high : x.cost ≤ 137 := by rw [c]; exact hi
  obtain ⟨_,hv,sc⟩ := Cuts.extremal x.nonempty x.distinct x.tree d high g
  cases rs with
  | nil => exact False.elim (x.nonempty same.symm)
  | cons r ts =>
    obtain ⟨law,pair,_⟩ := restrictions x m [] _ _ pack same.symm (by simp [entrySeam])
    obtain ⟨a,b⟩ := rowAccounts _ _ law
    rw [same] at a b
    exact ⟨law,pair,dir,by unfold score; rw [same,←b]; exact sc,by rw [←a]; exact hv⟩
end Seven.Reflection
