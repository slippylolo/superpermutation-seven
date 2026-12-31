import SevenPlus.Terminal
import SevenPlus.CatalogueBridge
namespace Seven.Prefix
open ClassTree

def nonpureSize (q : Config) :=
  ((q.ws.filter (fun w => cycleCost w != 1)).map List.length).sum

theorem counterexample (w : W) (h : Almanac.IsSuperpermutation 7 w) (short : w.length < 5902) :
    ∃ q : Config, q.minimal ∧ q.cost ≤ 137 ∧
      (∀ r : Config, r.cost = q.cost → r.p.length = q.p.length →
        nonpureSize q ≤ nonpureSize r) ∧
      (137 ≤ Cuts.discounted q.p q.ws → (∀ v ∈ q.ws, Cuts.gain v ≤ 0) →
       ∃ rs, packed rs ∧ states rs = q.p ∧ lawful rs ∧ rs.Pairwise apart ∧
         38 ≤ score rs ∧ heavies rs ≤ 12 ∧
         (31 ≤ units (terminal rs) →
          29 ≤ (terminal rs).length ∧
          ∃ f : Naming, Function.Injective f ∧ (∀ a, f a < 7) ∧
            ((terminal rs).take 20).map (token f) ∈ Beginnings.catalogue)) := by
  obtain ⟨q,b,mn,third⟩ := chooseMinimal w h nonpureSize
  have hi : q.cost ≤ 137 := by omega
  refine ⟨q,mn,hi,third,?_⟩
  intro lo np
  obtain ⟨rs,pk,eq,law,pa,sc,hv,term⟩ := kernelBeginning q mn lo hi np
  refine ⟨rs,pk,eq,law,pa,sc,hv,?_⟩
  intro long
  obtain ⟨n,beg⟩ := term long
  exact ⟨n,beginning_in_catalogue _ beg⟩
end Seven.Prefix
