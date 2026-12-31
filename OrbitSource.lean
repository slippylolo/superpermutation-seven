import OrbitBasis
import TwinCap
import Checked
namespace Seven.PositiveBridge.High.Orbit
open Prefix Cuts Losses137

private theorem splitPathOf {P : Rename.Perm} (h : pathOf P rs = xs++ys) :
    ∃ a b, rs=a++b ∧ pathOf P a=xs ∧ pathOf P b=ys := by
  simp only [pathOf,Lead.ids,List.map_map] at h ⊢
  exact List.map_eq_append_iff.mp h

theorem source (cfg : Candidate q) (budget : Twin.Improved q) (mem : j∈q.ws)
    (pos : 0<gain j) (d : Early.deficit j≤24) (o : Opening j rs y) :
    Gravity (pathOf (Rename.normalize y) rs) := by
  let P:=Rename.normalize y
  obtain ⟨_,hi,sl,_,fn⟩:=positiveRange q cfg mem pos
  have s:= (fn d).2.2.2 rs y o
  refine ⟨s,?_,?_⟩
  · have z:=o.cost
    have m:=o.mass
    obtain ⟨a,b⟩:=budget j mem pos
    have low:=(fn d).2.1
    unfold Early.slack at a
    unfold Elastic.debt at b
    unfold Early.deficit at d
    unfold bottom at low
    unfold gain mass at a b d pos sl low
    simp only [holes,pathLength,pathSize,shape,decide_eq_true_eq]
    omega
  · intro a u b split
    have base:=(s.segments a (u++b) u (b++a) (by simp [split]) (by simp)).1
    obtain ⟨l,r,e,_,ex⟩:=splitPathOf (show pathOf P rs=a++(u++b) by rw [split,List.append_assoc])
    obtain ⟨v,t,g,k,_⟩:=splitPathOf ex
    have chain:Closed j rs:=⟨o.turn,y,o.route⟩
    have ok:=chain.valid (Micro.treeCycles q.tree j mem).1
    rw [e,g] at ok
    have row:=ok.parts.2.parts.1
    have c:=allRows 8 43 43 (by decide) fortyThree _ row
    have d₁:=allRows 5 27 23 (by decide) twentySeven _ row
    have f:=allRows 7 38 26 (by decide) thirtyEight _ row
    change size u+Orbit.bound u.length≤6*u.length at base
    simp only [←k,pathSize,pathLength,gap] at base ⊢
    omega
end Seven.PositiveBridge.High.Orbit
