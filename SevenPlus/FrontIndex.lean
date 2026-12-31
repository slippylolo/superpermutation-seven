import SevenPlus.FrontGraph
import SevenPlus.EndIndex

namespace Seven.Front
open Prefix EndNames EndCost

def node (r : Row) := exitNode (num r)
def cell (d : Code) (r : Row) := (Front.graph d).rows.read (num r)

theorem rankCode (v : V) : rank (code Fin.val v) = Index.vId v := by
  rw [←name]
  change rank (ShortHoles.digits (Index.word (Index.vId v)))=_
  rw [digit_rank,Index.word_eq];rfl

theorem nodeParts (sz : sized r) :
    Front.node r / 2 = Index.vId (last r) ∧ (Front.node r%2==1)=(r.2==6) := by
  obtain ⟨a,b,_⟩ := pieces sz
  unfold Front.node exitNode
  rw [a,name,show num r%6=r.2-1 by omega,rotates,rankCode]
  change (2*Index.vId (last r)+_)/2=_ ∧ _
  by_cases six : r.2=6
  · simp [six];omega
  · simp [show (r.2-1==5)=false by simp;omega,six]

theorem cell_eq (d r) :
    Front.cell d r = {EndCost.cell d r with next:=Front.node r} := by
  simp only [Front.cell,Front.graph,EndCost.cell,EndCost.graph,build_eq,Front.item,Front.node]

private theorem same (u v : V) : (whole u).Perm (whole v) := by
  apply List.perm_iff_count.mpr
  intro a
  have x := whole_all u a
  have y := whole_all v a
  have z := whole_nd u
  have t := whole_nd v
  grind

private theorem head_code (f : Naming) (v : V) (i : Nat) (hi : i ≤ 6) :
    (code f v).take i = (v.val.take i).map f := by
  simp [code,whole,List.map_take,List.take_append,v.property.1,Nat.sub_eq_zero_of_le hi]


theorem raw (f : Naming) (r t : Row) (sz : sized t) (lg : legal r t) :
    token f t ∈ candidates (code f (last r)) (seam r t) := by
  let x := code f (last r)
  let y := code f t.1
  let d := seam r t
  have ds : d = 2 ∨ d = 3 := lg.1
  have xl : x.length = 7 := by simp [x,code,whole_len]
  have yl : y.length = 7 := by simp [y,code,whole_len]
  let p := x.take d ++ x.drop 6
  have keep : (x.take 6).drop d = y.take (6-d) := by
    rw [head_code _ _ _ (by decide),head_code _ _ _ (by omega),←List.map_drop,
        List.take_of_length_le (by simp [(last r).property.1])]
    exact congrArg (List.map f) ((fits_iff _ _ _).mp (search_ok _ _ _))
  have recX : x.take d ++ y.take (6-d) ++ x.drop 6 = x := by
    rw [←keep,show x.take d = (x.take 6).take d by simp [List.take_take,show d ≤ 6 by omega]]
    simp
  have per : (y.take (6-d) ++ p).Perm x := by
    unfold p
    rw [←List.append_assoc]
    exact (List.Perm.append_right _ List.perm_append_comm).trans (by rw [recX])
  have pp : p.Perm (y.drop (6-d)) := by
    apply (List.perm_append_left_iff (y.take (6-d))).mp
    rw [List.take_append_drop]
    exact per.trans ((same _ _).map f)

  change token f t ∈ candidates x d
  apply List.mem_flatMap.mpr
  refine ⟨y.drop (6-d),(Beginnings.permutations _ _ _ (by simp [xl]; omega)).mpr pp.symm,?_⟩
  apply List.mem_map.mpr
  refine ⟨t.2,by unfold sized at sz; simp; omega,?_⟩
  rw [keep,List.take_append_drop];rfl

theorem linked (sz : sized r) (tz : sized t) (ok : legal r t) (dis : apart r t) :
    num t ∈ next (Front.node r) (hseam r t) := by
  have d : (if hseam r t then 3 else 2)=seam r t := by
    rcases ok.1 with h|h <;> simp [hseam,h]
  have law := Reflection.Prior.ok Fin.val (fun _ _ h => Fin.ext h) r t [] ok
    (by simp [dis])
  simp only [next,(Front.nodeParts sz).1,(Front.nodeParts sz).2,d,name,List.mem_map,List.mem_filter]
  refine ⟨token Fin.val t,⟨Front.raw _ _ _ tz ok,?_⟩,rfl⟩
  unfold Beginnings.Prior.ok at law
  rw [Reflection.Guard.final_code] at law
  exact (Bool.and_eq_true_iff.mp law).1
end Seven.Front
