import SevenPlus.EndIndex
import SevenPlus.EndWalk
import SevenPlus.EndContext
namespace Seven.EndCost
open Prefix EndNames

def occupy (d : Code) (rs : List Row) := used (graph d).rows (rs.map (token Fin.val))
def start (rs : List Row) := first (rs.map (token Fin.val))

theorem occupy_cons (d r rs) : occupy d (r::rs)=occupy d rs ||| (cell d r).mask :=
  Nat.or_comm _ _

theorem occupied (h : (occupy d rs).testBit i=true) :
    ∃ s ∈ rs, (cell d s).mask.testBit i=true := by
  induction rs with
  | nil => simp [occupy,used] at h
  | cons t ts ih =>
    rw [occupy_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨s,m,y⟩ := ih h; exact ⟨s,.tail _ m,y⟩
    · exact ⟨t,.head _,h⟩

theorem cutLaw (a b : List Row) (h : lawful (a++b)) : lawful b := by
  induction a with
  | nil => exact h
  | cons r rs ih =>
    apply ih
    cases e : rs++b with
    | nil => trivial
    | cons t ts =>
      simp only [List.cons_append,e] at h
      exact h.2.2

theorem legalSize (h : lawful rs) (mem : r ∈ rs) : sized r := by
  obtain ⟨l,t,e⟩ := List.append_of_mem mem
  exact lawfulHead _ _ (cutLaw l (r::t) (e ▸ h))

theorem justFree (d : Code) (sp : (r::rs).Pairwise apart) (h : lawful (r::rs)) :
    occupy d rs &&& (cell d r).mask=0 := by
  apply Fast.noMeet
  intro i hi hj
  obtain ⟨s,m,hit⟩ := occupied hi
  have a := ((stepCell d (lawfulHead _ _ h)).2.1 i).mp hj
  have z := ((stepCell d (legalSize h (List.mem_cons_of_mem _ m))).2.1 i).mp hit
  obtain ⟨x,p,e⟩ := List.mem_map.mp a
  obtain ⟨y,q,g⟩ := List.mem_map.mp z
  have same := Index.cId_inj (g.trans e.symm)
  subst y
  exact (List.pairwise_cons.mp sp).1 s m x p q

theorem raw_value (v k) :
    rawMask v k=(Fast.reference (LongScan.cls false) (fun _ => 1) v k).mask := by
  rw [rawMask,Sole.read_eq];rfl

theorem mask_inc (v j k) (le : j ≤ k) : within (rawMask v j) (rawMask v k) := by
  simp only [raw_value]
  induction j generalizing v k with
  | zero => simp [within,Fast.reference]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have next := ih (Index.turn v) k (by omega)
      intro i
      simp only [Fast.reference,Nat.testBit_or,Bool.or_eq_true]
      exact fun h => h.elim Or.inl (fun x => Or.inr (next i x))

theorem cellMask (d r) : (cell d r).mask=occupiedBy (num r) := by
  simp only [cell,graph,build_eq,LongScan.prepared_eq,occupiedBy,raw_value,item]
  rfl

theorem coveredNode (d : Code) (sz : sized t) (ts : List Row) :
    within (known (node t)) (occupy d (t::ts)) := by
  have inc : within (known (node t)) (cell d t).mask := by
    rw [known,(nodeParts sz).1,(nodeParts sz).2,cellMask,occupiedBy,
        (pieces sz).1,(pieces sz).2.1]
    apply mask_inc
    have := sz.1
    unfold reserve
    by_cases h : t.2=6 <;> simp [h] <;> split <;> omega
  rw [occupy_cons,Nat.or_comm]
  exact inc.more _

theorem given (g : Graph) (ht : (if b then g.heavy else g.light)=offers g.rows g.fixed b)
    (link : z ∈ possible v b) (ok : g.fixed &&& (g.rows.read z).mask=0) :
    g.rows.read z ∈ choices g v b := by
  unfold choices
  rw [ht,offers,build_eq]
  have eq : (geometry b).read v=possible v b := by cases b <;> simp [geometry,light,heavy,build_eq]
  simp only [eq,List.mem_filterMap]
  exact ⟨z,link,by simp [ok]⟩

theorem canStep (d : Code) (sp : (r::t::ts).Pairwise apart) (h : lawful (r::t::ts))
    (w : within (graph d).fixed (occupy d (t::ts))) :
    cell d r ∈ choices (graph d) (node t) (hseam r t) := by
  apply given
  · cases hseam r t <;> rfl
  · have st := lawfulHead _ _ h.2.2
    have can := linked h.1 st h.2.1 ((List.pairwise_cons.mp sp).1 _ (.head _))
    have meet := (coveredNode d st ts).free (justFree d sp h)
    rw [cellMask] at meet
    simp only [possible,List.mem_filter,beq_iff_eq]
    exact ⟨can,meet⟩
  · exact w.free (justFree d sp h)
end Seven.EndCost
