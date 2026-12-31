import SevenPlus.PriceTree
import SevenPlus.DirectArms

namespace Seven.Direct
open Prefix Reflection ClassTree EndNames

def rebate (g : Int) := if 2 ≤ g then (26000:Int) else 0
def assign (P : Rename.Perm) (c : WholeGate.Code) : Prices :=
  { p := Rename.pull P (Dense.price c.p)
    scale := c.unit
    epsilon := 0
    allowance := -85000
    maximum := 26000
    D := fun g _ _ => rebate g
    penalty := by omega
    monotone := by
      intro u _ _ v _ _ le _ _
      unfold rebate
      split <;> split <;> omega }

def economic (d : Code) : Bool :=
  decide (d.cost=weight d.label ∧ d.ceiling+d.offset=height d.label ∧ d.c.excess=0) &&
  d.c.mask == mask d.label &&
  (List.range 720).all (fun i => !d.c.mask.testBit i || d.c.p i == 0) &&
  decide ((d.c.unit:Int)*d.cost+d.c.total > (d.c.unit:Int)*137 - 85000) &&
  MicroGate.cycleCheck d.c

theorem pay (d : Code) (P : Rename.Perm) (h : Eligible q s b)
    (profs : ∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w)
    (eq : terminal s = a++f) (here : names (move P a)=d.label)
    (eco : economic d = true)
    (front : Payment.value (Dense.price d.c.p) (states (move P f)) -
      (d.c.unit:Int)*((units (terminal s):Int)-units a) ≤
      -85000 + if endGain (terminal s) ≤ 33 then (26000:Int) else 0)
    (back : Payment.value (Dense.price d.c.p) (states (move P b)) -
      (d.c.unit:Int)*backCost b (terminal s) ≤
      if 2 ≤ ((states b).length:Int)-5*backCost b (terminal s) then -26000 else 0) :
    Reflection.Pass (assign P d.c) q b (terminal s) a f := by
  have H := h.2.2.2.2.2
  simp only [economic,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at eco
  obtain ⟨⟨⟨⟨⟨cost,_,fee⟩,msk⟩,zero⟩,strict⟩,cycle⟩ := eco
  have law := lawful_move P a (firstLaw a f (eq ▸ suffix_law H.allowed ⟨b,H.split.symm⟩))
  have fix := fixed d law here msk
  rw [move_states] at fix
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k mem
    have hit : hits cls ((states a).map (Rename.state P)) (Rename.cell P k) := by
      unfold hits
      rw [Rename.classes_map]
      exact List.mem_map.mpr ⟨k,mem,rfl⟩
    have bit := (fix _).mpr hit
    have test := zero _ (List.mem_range.mpr (Index.cId_lt (Rename.cell P k)))
    change d.c.p (Index.cId (Rename.cell P k)) = 0
    simpa [bit] using test
  · have cy := MicroGate.cycleRename q (by simp [h.2.2.1]) h.2.2.2.1 profs P fix cycle
    simpa only [assign,fee,Int.ofNat_zero] using cy
  · change rebate (35-endGain (terminal s)) ≤ 26000
    unfold rebate
    split <;> omega
  · rw [cost,←here,weight_named _ law,units_move] at strict
    simp only [assign,Rename.full_map,d.c.full]
    omega
  · rw [move_states,← Rename.value_map] at front
    simp only [planned,assign,Int.zero_mul,Int.sub_zero]
    unfold rebate
    split <;> split at front <;> omega
  · rw [move_states,← Rename.value_map] at back
    simp only [observed,assign]
    unfold rebate
    split <;> split at back <;> omega

theorem picked (t : List Row) (d : Code) (f : Naming) (c : Beginnings.Scopes.Scope)
    (fit : c.applies (t.map (token f))) (eq : c.rows=d.label) :
    (t.take c.rows.length).map (token f) = d.label := by
  obtain ⟨z,s⟩ := fit.1
  rw [List.map_take,←s]
  simpa using eq
end Seven.Direct
