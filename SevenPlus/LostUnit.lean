import SevenPlus.Sparse124
namespace Seven.Cuts.Early.LossTest
open ClassTree

def highObstruction (ks : Strings) (b : Int) :=
  (∃ u, longTest ks u ∧ (ks.length = 1 → 3+b ≤ score u)) ∨
  (∃ u, singleTest ks b u) ∨
  (∃ u v, pairTest ks [] [] b u v)

private theorem singleTotals (ks : Strings) (m : u ∈ ks) (n : ks.length = 1) :
    total earning ks = earning u ∧ total score ks = score u := by
  cases ks with
  | nil => simp at m
  | cons y ys =>
    have e : ys = [] := by simpa using n
    simp [e] at m
    simp [total,e,m]

theorem highCases (cut : Partition p ks) (sp : simple cls p)
    (budget : total charge ks ≤ 136) (earn : 35 ≤ total earning ks)
    (high : 3+b ≤ total score ks) (bp : 1 ≤ b) :
    highObstruction ks b := by
  have valid := cut.allGood
  by_cases big : ∃ u ∈ ks, 0 < score u ∧ 29 ≤ openCost u
  · obtain ⟨u,m,pos,lo⟩ := big
    have cap := (feasible ks valid).2 u m
    change openCost u+1 ≤ total charge ks at cap
    have only (n : ks.length = 1) : 35 ≤ earning u ∧ 3+b ≤ score u := by
      obtain ⟨e,x⟩ := singleTotals ks m n
      omega
    exact .inl ⟨u,⟨m,lo,by omega,pos,fun n => by have := only n;omega⟩,fun n => (only n).2⟩
  have cap (u : List V) (m : u ∈ ks) (pos : 0 < score u) : openCost u ≤ 28 := by
    by_cases lo : 29 ≤ openCost u
    · exact (big ⟨u,m,pos,lo⟩).elim
    · omega
  by_cases single : ∃ u, singleTest ks b u
  · exact .inr (.inl single)
  have small := middle ks valid earn high cap (fun u m => single ⟨u,m⟩)
  have hi (u : List V) (m : u ∈ ks) : score u ≤ 3 := by
    by_cases pos : 0 < score u
    · have := small u m pos
      unfold tiny at this
      omega
    · omega
  by_cases pair : ∃ u v, positivePair ks u v
  · obtain ⟨u,v,pair⟩ := pair
    obtain ⟨pu,pv,rest,re⟩ := pair
    have mu := re.mem_iff.mpr (show u ∈ u::v::rest by simp)
    have mv := re.mem_iff.mpr (show v ∈ u::v::rest by simp)
    have pm : p.Perm ((u++v)++rest.flatten) := by
      simpa [cut.flatten,List.append_assoc] using re.flatten
    have sj := (pm.map cls).nodup_iff.mp sp
    rw [List.map_append] at sj
    have both : simple cls (u++v) := (List.nodup_append.mp sj).1
    have win := selected ks [u,v] rest b 3 True re high
      (fun x m => hi x (re.mem_iff.mpr (by simp [m])))
      (by simpa using And.intro pu pv) (by
        intro all
        exact ⟨(allPositive ks valid earn (fun x m => cap x m (all x m))).1,by simp⟩)
    exact .inr (.inr ⟨u,v,.inl ⟨pu,pv,rest,re⟩,both,small _ mu pu,small _ mv pv,
      by simpa [total] using win⟩)
  · have := (onlyOne ks hi (fun u v m => pair ⟨u,v,m⟩)).1
    omega
end Seven.Cuts.Early.LossTest
