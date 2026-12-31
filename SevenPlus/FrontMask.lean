import SevenPlus.FrontIndex
import SevenPlus.EndMask

namespace Seven.Front
open Prefix EndNames EndCost

private theorem fields {x y : Item} (h : x={y with next:=n}) :
    x.next=n ∧ x.mask=y.mask ∧ x.value=y.value ∧ x.score=y.score ∧ x.five=y.five := by
  rw [h]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem cellFacts (d : Code) (r : Row) :
    (Front.cell d r).next=Front.node r ∧
    (Front.cell d r).mask=(EndCost.cell d r).mask ∧
    (Front.cell d r).value=(EndCost.cell d r).value ∧
    (Front.cell d r).score=(EndCost.cell d r).score ∧
    (Front.cell d r).five=(EndCost.cell d r).five := fields (cell_eq d r)

theorem rowMask (d : Code) (r : Row) : (Front.cell d r).mask = (EndCost.cell d r).mask :=
  (cellFacts d r).2.1

theorem startMask (d : Code) (a : List Row) :
    used (Front.graph d).rows (a.map (token Fin.val)) = occupy d a := by
  induction a with
  | nil => simp only [occupy,List.map_nil,used]
  | cons r rs ih =>
    rw [List.map_cons,used,ih,occupy_cons,Nat.or_comm]
    exact congrArg (fun u=>occupy d rs ||| u) (rowMask d r)

theorem occupy_add (d : Code) (a : List Row) (s : Row) :
    occupy d (a++[s]) = occupy d a ||| (Front.cell d s).mask := by
  rw [rowMask]
  induction a with
  | nil => simp [occupy,used,EndCost.cell,num]
  | cons r rs ih =>
    rw [List.cons_append,occupy_cons,ih,occupy_cons,Nat.or_assoc,Nat.or_assoc,
        Nat.or_comm (EndCost.cell d s).mask]

theorem freeRow (d : Code) (sp : (p++t::ts).Pairwise apart) (law : lawful (p++t::ts)) :
    occupy d p &&& (Front.cell d t).mask=0 := by
  rw [rowMask]
  apply Fast.noMeet
  intro i hi hj
  obtain ⟨s,m,hit⟩ := occupied hi
  have a := ((stepCell d (legalSize law (r:=t) (by simp))).2.1 i).mp hj
  have z := ((stepCell d (legalSize law (List.mem_append_left _ m))).2.1 i).mp hit
  obtain ⟨x,hx,e⟩ := List.mem_map.mp a
  obtain ⟨y,hy,g⟩ := List.mem_map.mp z
  have same := Index.cId_inj (g.trans e.symm)
  subst y
  exact (List.pairwise_append.mp sp).2.2 s m t (.head _) x hy hx

private theorem single (v : V) : claims (v,1) = [v] := by
  simp [claims,visits,rotate]

theorem smaller (d : Code) (sz : sized s) :
    within (Front.known (Front.node s)) (Front.cell d s).mask := by
  rw [rowMask,Front.known,(Front.nodeParts sz).1,(Front.nodeParts sz).2]
  by_cases six : s.2=6
  · have turn : rotate (last s) 1=s.1 := by
      apply Subtype.ext
      obtain ⟨a,b,c,d,e,g,eq⟩ := sixLetters s.1
      simp [rotate,last,eq,six,List.rotateLeft]
    rw [Index.turn_eq,turn,cellMask,occupiedBy,(pieces sz).1,(pieces sz).2.1]
    simp [six,reserve,within]
  · let v : Row := (last s,1)
    have vs : sized v := by simp [v,sized]
    have eq : (EndCost.cell d v).mask=rawMask (Index.vId (last s)) 1 := by
      rw [cellMask,occupiedBy,(pieces vs).1,(pieces vs).2.1];rfl
    simp only [beq_iff_eq,six,↓reduceIte,←eq]
    intro i yes
    rw [(stepCell d vs).2.1 i,show claims v = [last s] from single _] at yes
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at yes
    rw [(stepCell d sz).2.1 i,yes]
    have mem : last s ∈ claims s := by
      apply List.mem_map.mpr
      refine ⟨s.2-1,?_,rfl⟩
      have := sz.1
      simp only [List.mem_range]
      split <;> omega
    exact List.mem_map_of_mem (List.mem_map_of_mem mem)

theorem given (g : Graph) (ht : (if b then g.heavy else g.light)=Front.offers g.rows g.fixed b)
    (link : z ∈ Front.possible v b) (ok : g.fixed &&& (g.rows.read z).mask=0) :
    g.rows.read z ∈ choices g v b := by
  unfold choices
  rw [ht,Front.offers,build_eq]
  have eq : (Front.geometry b).read v=Front.possible v b := by
    cases b <;> simp [Front.geometry,Front.light,Front.heavy,build_eq]
  simp only [eq,List.mem_filterMap]
  exact ⟨z,link,by simp [ok]⟩

theorem canStep (d : Code) (sz : sized s) (tz : sized t) (leg : legal s t) (ap : apart s t)
    (w : within (Front.graph d).fixed (occupy d (p++[s])))
    (free : occupy d (p++[s]) &&& (Front.cell d t).mask=0) :
    Front.cell d t ∈ choices (Front.graph d) (Front.node s) (hseam s t) := by
  apply Front.given
  · cases hseam s t <;> rfl
  · have inc := (smaller d sz).more (occupy d p)
    rw [Nat.or_comm,←occupy_add] at inc
    have meet := inc.free free
    rw [rowMask,cellMask] at meet
    simp only [Front.possible,List.mem_filter,beq_iff_eq]
    exact ⟨Front.linked sz tz leg ap,meet⟩
  · exact w.free free
end Seven.Front
