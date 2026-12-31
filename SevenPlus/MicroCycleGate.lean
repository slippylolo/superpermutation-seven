import SevenPlus.MicroIndex
namespace Seven.MicroGate
open Micro WholeGate ClassTree

def supports (_defer : Unit := ()) : List Entry :=
  (lines ++ entries).map fun e => (e.1,e.2.map index)

def supportOK (c : Code) (e : Entry) : Bool :=
  if (e.2.filter (masked c)).length ≤ 1 then
    let need := Payment.sum (fun i => (c.p i:Int)) e.2 - ((c.unit:Int)+c.excess)*e.1
    e.2.all (fun i => decide (need ≤ c.p i))
  else true

def cycleCheck (c : Code) := supports.all (supportOK c)

theorem affordableCode (fixed : Code.fixed c a) (ok : cycleCheck c = true) :
    affordable (c.p ∘ index) ((c.unit:Int)+c.excess) (blocked a) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨cost,ids⟩ hit
  have accept := List.all_eq_true.mp ok (cost,ids.map index)
    (List.mem_map.mpr ⟨(cost,ids),hit,rfl⟩)
  unfold supportOK at accept
  unfold withinBudget
  have e : ((ids.map index).filter (masked c)).length =
      (ids.filter (fun i => decide (i ∈ blocked a))).length := by
    simp [List.filter_map,Function.comp_def,fixedKey fixed]
  rw [e] at accept
  split
  · rename_i h
    simp only [h,ite_true,Payment.sum,List.map_map,Function.comp_def,List.all_eq_true] at accept
    simp only [Payment.sum,Function.comp_def,List.all_eq_true]
    intro i m
    exact accept _ (List.mem_map.mpr ⟨i,m,rfl⟩)
  · rfl

theorem cyclePass (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (profiles : ∀ w ∈ q.ws, cycleCost w = 1 ∨ smallProfile w)
    (fixed : Code.fixed c a) (check : cycleCheck c = true) :
    ∀ w ∈ q.ws, atMostOne cls a w →
      Payment.newValue (Dense.price c.p) w ≤ ((c.unit:Int)+c.excess)*cycleCost w := by
  have eq : fromKeys (c.p ∘ index) = Dense.price c.p := by
    funext k
    exact congrArg c.p (decode k)
  rw [←eq]
  exact fun w m one => pricedCycle q lim lb w m (profiles w m) _ _ a (affordableCode fixed check) one
end Seven.MicroGate
