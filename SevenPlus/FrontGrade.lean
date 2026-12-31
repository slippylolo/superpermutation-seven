import SevenPlus.FrontMask
import SevenPlus.FrontWalk
import SevenPlus.EndGrade
import SevenPlus.EndMatch
import SevenPlus.Active
import SevenPlus.Fives
namespace Seven.Front
open EndNames EndCost Prefix Reflection

structure Context (t : List Row) : Prop where
  law : lawful t
  apart : t.Pairwise Prefix.apart
  simple : ClassTree.simple cls (states t)
  strict : ∀ p u, p ≠ [] → t=p++u → score u < score t
  total : units t + fives t ≤ 137
  high : 38+(fives t:Int) ≤ score t
  long : 31 ≤ units t

theorem context (h : Eligible q rs b) (long : 31 ≤ units (terminal rs)) :
    Context (terminal rs) := by
  have hp := h.2.2.2.2.2
  have spec := terminalSpec rs hp.allowed hp.distinctClaims
  have sp := q.distinct
  rw [←hp.represents,hp.split] at sp
  simp only [ClassTree.simple,states,List.flatMap_append,List.map_append,List.nodup_append] at sp
  have fs := hp.fivesCost h.1
  rw [hp.split] at fs
  simp only [fives,List.filter_append,List.length_append] at fs
  change ((fives b + fives (terminal rs):Nat):Int) ≤ attached q at fs
  have lim := hp.budget
  unfold Reflection.slack at lim
  refine ⟨spec.2.1,spec.2.2.1,sp.2.1,?_,by omega,by omega,long⟩
  intro p u ne eq
  have hi := lastMinimum rs u ((show u.IsSuffix (terminal rs) from ⟨p,eq.symm⟩).trans spec.1)
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  have := List.length_pos_iff.mpr ne
  omega

theorem Context.move (h : Context t) (P : Rename.Perm) : Context (EndNames.move P t) := by
  refine ⟨lawful_move P _ h.law,apart_move P _ h.apart,?_,?_,by simpa using h.total,
    by simpa using h.high,by simpa using h.long⟩
  · rw [move_states,Rename.simple_map];exact h.simple
  · intro p u ne eq
    have e := congrArg (EndNames.move P.symm) eq
    rw [move_append,show EndNames.move P.symm (EndNames.move P t)=t from Rename.rows_left ..] at e
    simpa using h.strict _ _ (by simpa [EndNames.move] using ne) e

theorem reaches (h : Front.Context t) (eq : t=p++u) (ne : p≠[]) :
    Front.good (units p) (fives p) (score p)=true := by
  have sm := h.strict p u ne eq
  have lim := h.total
  have hi := h.high
  have fv : fives t=fives p+fives u := by simp [eq,fives,List.filter_append]
  have pieces := unitsPlus p u
  rw [←eq] at pieces
  have bud : units u ≤ 137-units p-fives p := by omega
  have b := intervalScoreBudget p u [] (by simpa [←eq] using h.law)
    (by simpa [←eq] using h.simple) bud
  have le : score t ≤ score p + score u := by
    rw [eq] at pieces ⊢
    simp only [score,states,List.flatMap_append,List.length_append];omega
  simp only [Front.good,budget,build_eq,budget_eq,decide_eq_true_eq];omega

theorem finalBridge (p : List Row) (s r : Row) (rs : List Row) :
    Reflection.bridge (p++[s]) (r::rs)=Reflection.toll s r := by
  induction p with
  | nil => rfl
  | cons a as ih => cases as with
    | nil => rfl
    | cons b bs => simpa [Reflection.bridge] using ih

theorem heavyGate (h : Front.Context t) (eq : t=(p++[s])++r::rs)
    (heavy : hseam s r=true) : 26 < score (p++[s]) := by
  have hi := h.strict (p++[s]) (r::rs) (by simp) eq
  have e := congrArg List.sum (ticks_append (p++[s]) (r::rs))
  simp only [←eq,charged,List.sum_append,ticks_score,finalBridge,Reflection.toll,
    show seam s r=3 from beq_iff_eq.mp heavy] at e
  change score t=score (p++[s])+(-26)+score (r::rs) at e
  omega

theorem advance (d : Code) (ok : legal s r) (sz : sized r) (p : List Row) :
    units (p++[s])+EndCost.weight (hseam s r) = units ((p++[s])++[r]) ∧
    score (p++[s])+drift (hseam s r) (Front.cell d r) = score ((p++[s])++[r]) ∧
    fives (p++[s])+(Front.cell d r).five = fives ((p++[s])++[r]) := by
  obtain ⟨_,_,_,pts,f⟩ := stepCell d sz
  have cost : units (p++[s])+EndCost.weight (hseam s r)=units ((p++[s])++[r]) := by
    rw [unitsAdd (p++[s]),charged,List.length_append,ticks_size,finalBridge]
    rcases ok.1 with a|a <;> simp [Reflection.toll,EndCost.weight,hseam,a,units,heavies] <;> omega
  refine ⟨cost,?_,?_⟩
  · simp only [score,←cost,states,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,visits,List.length_map,List.length_range,drift,(cellFacts d r).2.2.2.1,pts]
    cases hseam s r <;> simp [EndCost.weight] <;> omega
  · rw [(cellFacts d r).2.2.2.2]
    rw [f]; by_cases e : r.2=5 <;> simp [fives,List.filter_append,-List.append_assoc,e]

def payment (d : Code) (p f : List Row) :=
  Payment.value (Dense.price d.c.p) (states f) -
    (d.c.unit:Int)*((units (p++f):Int)-units p)

theorem payStep (d : Code) (ok : legal s r) (sz : sized r) (p rs : List Row) :
    Front.payment d (p++[s]) (r::rs) =
      (Front.cell d r).value - EndCost.toll (Front.graph d) (hseam s r) +
        Front.payment d ((p++[s])++[r]) rs := by
  have step := (Front.advance d ok sz p).1
  have eq : (units ((p++[s])++r::rs):Int)-units (p++[s]) =
      EndCost.weight (hseam s r) +
      ((units (((p++[s])++[r])++rs):Int)-units ((p++[s])++[r])) := by
    rw [List.append_assoc (p++[s]),List.singleton_append];omega
  simp only [Front.payment,eq,Int.mul_add,states_cons,Payment.valueAppend, (cellFacts d r).2.2.1,
    (stepCell d sz).2.2.1]
  cases hseam s r <;> simp [EndCost.weight,EndCost.toll,Front.graph] <;> omega
end Seven.Front
