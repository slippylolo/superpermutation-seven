import SevenPlus.TicksCut
namespace Seven.Reflection
open Prefix ClassTree

def tertiary (q : Config) :=
  ∀ r : Config, r.cost = q.cost → r.p.length = q.p.length → nonpureSize q ≤ nonpureSize r

structure Profile (x : Config) (rs b : List Row) : Prop where
  packedRows : packed rs
  represents : states rs = x.p
  allowed : lawful rs
  distinctClaims : rs.Pairwise apart
  split : rs = b ++ terminal rs
  direction : longer rs
  heaviest : heavies rs ≤ 12
  top : 38 ≤ score rs
  total : (units rs : Int) + attached x = 137
  exactScore : score rs = 38 + attached x + 5*loss x
  budget : attached x ≤ slack (terminal rs)
  beforeCost : beforeLower (terminal rs) ≤ (charged b (terminal rs)).length
  beforeGain : 35 - ((states (terminal rs)).length - 5*(units (terminal rs) : Int)) ≤
    (states b).length - 5*((charged b (terminal rs)).length : Int)
  nonpositive : ∀ u : List Int, u.IsPrefix (charged b (terminal rs)).reverse → u.sum ≤ 0
  forecast : prediction (terminal rs) ≤ actual b (terminal rs)
  member : 31 ≤ units (terminal rs) →
    29 ≤ (terminal rs).length ∧
    ∃ f : Naming, Function.Injective f ∧ (∀ a, f a < 7) ∧
      ((terminal rs).take 20).map (token f) ∈ Beginnings.catalogue

theorem orientedProfile (q : Config) (mn : q.minimal) (third : tertiary q)
    (lo : 137 ≤ Cuts.discounted q.p q.ws) (hi : q.cost ≤ 137)
    (np : ∀ w ∈ q.ws, Cuts.gain w ≤ 0) :
    ∃ x rs b, (x = q ∨ x = swap q) ∧ x.minimal ∧ tertiary x ∧ x.cost = 137 ∧
      137 ≤ Cuts.discounted x.p x.ws ∧ (∀ w ∈ x.ws, Cuts.gain w ≤ 0) ∧ Profile x rs b := by
  obtain ⟨x,side,minx,c,n,f,d,g,rs,pk,e,law,pa,dir,sc,heavy⟩ :=
    extremalOrientation q mn lo hi np
  have tx : tertiary x := by
    intro r cost size
    rw [f]
    exact third r (cost.trans c) (size.trans n)
  obtain ⟨_,_,_,_,ledger⟩ := Cuts.treeLedger x.p x.ws x.nonempty x.distinct x.tree
  have high : x.cost ≤ 137 := by rw [c]; exact hi
  have exactCost : x.cost = 137 := (ledger.extremal d high g).2.2.2.1
  obtain ⟨b,split⟩ := suffix rs
  obtain ⟨budget,low,bgain⟩ := profileBounds x exactCost g rs b e law split.symm
  obtain ⟨total,scoreSum,_⟩ := profile x exactCost g rs e law
  have sp : simple cls (states rs) := by rw [e]; exact x.distinct
  have test := comparison rs b _ split.symm (packedSizes _ pk) law sp dir sc low
  refine ⟨x,rs,b,side,minx,tx,exactCost,d,g,pk,e,law,pa,split.symm,dir,heavy,sc,
    total,scoreSum,budget,low,bgain,backwardsNonpos rs b split.symm,test,?_⟩
  intro long
  obtain ⟨length,start⟩ := terminalBeginning rs law pa heavy sc long
  exact ⟨length,beginning_in_catalogue _ start⟩

theorem orientedWord (w : W) (h : Almanac.IsSuperpermutation 7 w) (short : w.length < 5902) :
    ∃ q : Config, q.minimal ∧ tertiary q ∧ q.cost ≤ 137 ∧
      (137 ≤ Cuts.discounted q.p q.ws → (∀ v ∈ q.ws, Cuts.gain v ≤ 0) →
        ∃ x rs b, (x = q ∨ x = swap q) ∧ x.minimal ∧ tertiary x ∧ x.cost = 137 ∧
          137 ≤ Cuts.discounted x.p x.ws ∧ (∀ v ∈ x.ws, Cuts.gain v ≤ 0) ∧ Profile x rs b) := by
  obtain ⟨q,b,mn,third⟩ := chooseMinimal w h nonpureSize
  have hi : q.cost ≤ 137 := by omega
  exact ⟨q,mn,third,hi,fun lo np => orientedProfile q mn third lo hi np⟩

end Seven.Reflection
