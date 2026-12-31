import SevenPlus.EndMask
import SevenPlus.ScoreCap
namespace Seven.EndCost
open EndNames Prefix Reflection

theorem budget_eq : budgetBound=Prefix.Q := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [budgetBound,Prefix.Q,ih];rfl

theorem unitsPlus (p q : List Row) : units p + units q ≤ units (p++q) := by
  rw [unitsAdd,charged,List.length_append,ticks_size];omega

theorem reaches (h : Context d r a A L) (eq : r++a=p++t) :
    good d (units t) (fives t) (score t)=true := by
  have tmax := h.suffix t ⟨p,eq.symm⟩
  have high := h.suffix (r++a) ⟨[],rfl⟩
  have sc := h.height
  have f := h.fives
  have cost := h.total
  have nn := h.nonneg
  have pieces := unitsPlus p t
  rw [eq] at cost f sc high
  have fsum : fives (p++t) = fives p + fives t := by simp [fives,List.filter_append]
  rw [fsum] at f
  have bud : units p ≤ 137-units t-fives t := by omega
  have b := intervalScoreBudget [] p t (eq ▸ h.law) (eq ▸ h.simple) bud
  have le : score (p++t) ≤ score p + score t := by
    simp only [score,states,List.flatMap_append,List.length_append];omega
  simp only [good,budget,build_eq,budget_eq,decide_eq_true_eq];omega

theorem advance (d : Code) (ok : legal r t) (sz : sized r) (ts : List Row) :
    units (t::ts)+EndCost.weight (hseam r t) = units (r::t::ts) ∧
    score (t::ts)+drift (hseam r t) (cell d r) = score (r::t::ts) ∧
    fives (t::ts)+(cell d r).five = fives (r::t::ts) := by
  obtain ⟨_,_,_,pts,f⟩ := stepCell d sz
  have cost : units (t::ts)+EndCost.weight (hseam r t) = units (r::t::ts) := by
    rcases ok.1 with a|a <;> simp [units,heavies,weight,hseam,a] <;> omega
  refine ⟨cost,?_,?_⟩
  · simp only [score,←cost,states_cons,List.length_append,visits,List.length_map,List.length_range,
      drift,pts]
    cases hseam r t <;> simp [weight] <;> omega
  · rw [f]; by_cases e : r.2=5 <;> simp [fives,e]

def payment (d : Code) (p t : List Row) :=
  Payment.value (Dense.price d.c.p) (states p) - (d.c.unit:Int)*backCost p t

theorem payStep (d : Code) (ok : legal r t) (sz : sized r) (p ts : List Row) :
    payment d (p++[r]) (t::ts) =
      (cell d r).value - EndCost.toll (graph d) (hseam r t) + payment d p (r::t::ts) := by
  have a := (advance d ok sz ts).1
  have c := unitsAdd (p++[r]) (t::ts)
  have b := unitsAdd p (r::t::ts)
  rw [List.append_assoc,List.singleton_append] at c
  have eq : backCost (p++[r]) (t::ts) =
      backCost p (r::t::ts) + EndCost.weight (hseam r t) := by unfold backCost;omega
  simp only [payment,eq,Int.mul_add,states,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,Payment.valueAppend,(stepCell d sz).2.2.1]
  cases hseam r t <;> simp [EndCost.weight,EndCost.toll,graph] <;> omega
end Seven.EndCost
