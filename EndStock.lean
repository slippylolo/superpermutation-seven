import StockCut
namespace Seven.Cost137.Stock
open ClassTree Prefix Reflection

private theorem pieces (a : List Row) (la : lawful a) (sp : simple cls (states a)) :
    ∃ ks : Cuts.Strings, ks.flatten=states a ∧ (∀ u∈ks, Cuts.good u) ∧
      Cuts.total Cuts.charge ks ≤ (units a:Int)+1 := by
  cases a with
  | nil => exact ⟨[],rfl,by simp,by simp only [Cuts.total,List.map_nil,List.sum_nil];omega⟩
  | cons x xs =>
    have cost := (rowAccounts x xs la).2
    have nz : states (x::xs) ≠ [] := by
      obtain ⟨ys,e,_⟩ := endpoints x (lawfulHead _ _ la).1
      simp [e]
    obtain ⟨ks,h⟩ := Cuts.openPartition _ nz sp
    have eq := h.cost
    exact ⟨ks,h.flatten,h.allGood,by omega⟩

theorem ends (ok : Eligible q rs b) (nn : 0 ≤ loss q) :
    23*attached q+80*loss q ≤ 730 ∨ 78 ≤ units (terminal rs) := by
  have k := peaks ok
  have prof := ok.2.2.2.2.2
  have e := prof.exactScore
  have i := k.2.2.1
  have h := k.2.2.2.1
  have ia := k.2.1.1
  have ht := k.1.1
  rcases k.2.2.2.2 with x|x
  · left
    obtain ⟨z,bz⟩ := x.1
    let a:=initial rs
    let t:=terminal rs
    have eq : rs = a++(z++t) := by rw [←List.append_assoc,bz];exact prof.split
    have lau : lawful (a++(z++t)) := by rw [←eq];exact prof.allowed
    have lt := EndNames.suffix_law prof.allowed (a:=t) ⟨b,prof.split.symm⟩
    have sp : simple cls (states a ++ states t) := by
      have u : simple cls (states (a++(z++t))) := by rw [←eq,prof.represents];exact q.distinct
      simp only [simple,states,List.flatMap_append,List.map_append,List.nodup_append] at u ⊢
      grind
    have spl:=sp
    rw [simple,List.map_append,List.nodup_append] at spl
    obtain ⟨l,L,g,d⟩:=pieces a (Direct.firstLaw _ _ lau) spl.1
    obtain ⟨r,R,g',d'⟩:=pieces t lt spl.2.1
    have small := x.2.1
    have ez : (l++r).flatten=states a++states t := by rw [List.flatten_append,L,R]
    have pay := (Cuts.total_scores (l++r)).1
    rw [Cuts.total_mass,ez,List.length_append] at pay
    have bound := Cuts.total_append Cuts.charge l r
    have scoreA : score a=5*((states a).length:Int)-26*units a := rfl
    have scoreT : score t=5*((states t).length:Int)-26*units t := rfl
    dsimp only [a,t] at d d' scoreA scoreT pay
    by_cases grade : 3*Cuts.total Cuts.charge (l++r)-8*Cuts.total Cuts.earning (l++r) ≤ 5
    · have good : ∀ u∈l++r, Cuts.good u := fun u m=>(List.mem_append.mp m).elim (g u) (g' u)
      have low := NearFive.atMost26 (l++r) good (by rw [ez];exact sp) grade
      omega
    · by_cases enough : 23*attached q+80*loss q ≤ 730
      · exact enough
      have hi : 52 < score (terminal rs) := by omega
      have tight : (units (terminal rs):Int) + units (initial rs) ≤ 134-attached q := by omega
      have total : 8 * (score (terminal rs)+score (initial rs)) ≤
          7 * ((units (terminal rs):Int) + units (initial rs)) + 400 := by omega
      omega
  · have v:=x.1;omega
end Seven.Cost137.Stock
