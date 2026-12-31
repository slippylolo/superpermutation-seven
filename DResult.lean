import DProof
import SevenPlus.ScopedLoss
import SevenPlus.PriceTree
import SevenPlus.DirectGate

namespace Seven.Discount
open Scale Direct Prefix Reflection ClassTree EndNames

def assign (P : Rename.Perm) (d : Code) (r : Rate) : Prices :=
  { p := Rename.pull P (Dense.price d.c.p)
    scale := d.c.unit
    epsilon := d.c.excess
    allowance := d.x
    maximum := r.maximum
    D := r.discount
    penalty := by omega
    monotone := r.monotone }

def economic (d : Code) : Bool :=
  decide (d.cost=weight d.label ∧ d.ceiling+d.offset=height d.label) &&
  d.c.mask == mask d.label &&
  (List.range 720).all (fun i => !d.c.mask.testBit i || d.c.p i == 0) &&
  decide ((d.c.unit:Int)*d.cost+d.c.total > (d.c.unit:Int)*137 + d.x)

theorem pay (d : Code) (r : Rate) (P : Rename.Perm) (h : Eligible q s b)
    (profs : ∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w)
    (eq : terminal s = a++f) (here : names (move P a)=d.label)
    (eco : economic d = true) (cycle : MicroGate.cycleCheck d.c=true)
    (front : Payment.value (Dense.price d.c.p) (states (move P f)) -
      (d.c.unit:Int)*((units (terminal s):Int)-units a) ≤
      DTable.target d r (units (terminal s)) (score (terminal s)))
    (back : Payment.value (Dense.price d.c.p) (states (move P b)) -
      (d.c.unit:Int)*backCost b (terminal s) ≤
      max (-(r.maximum:Int)) (-(r.discount (((states b).length:Int)-5*backCost b (terminal s)) (actual b (terminal s)) (backCost b (terminal s))))) :
    Reflection.Pass (assign P d r) q b (terminal s) a f := by
  have H := h.2.2.2.2.2
  simp only [economic,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at eco
  obtain ⟨⟨⟨⟨cost,_⟩,msk⟩,zero⟩,strict⟩ := eco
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
    exact cy
  · exact r.cap _ _ _
  · rw [cost,←here,weight_named _ law,units_move] at strict
    simp only [assign,Rename.full_map,d.c.full]
    omega
  · rw [move_states,← Rename.value_map] at front
    simpa only [DTable.target,DTable.debt,slack,planned,assign,due_ok] using front
  · rw [move_states,← Rename.value_map] at back
    exact back
theorem sameRise (P : Rename.Perm) (b t : List Row) : actual (move P b) (move P t) = actual b t := by
  have eq : hasRise (move P b) (move P t) = hasRise b t := by
    unfold hasRise
    rw [charged_move]
  unfold actual
  rw [eq]

theorem check_ok (ends : LongEnds) (c : Beginnings.Scopes.Scope) (d : Code)
    (z : DTable.Plan d)
    (eq : c.rows=d.label) (ne : d.label≠[])
    (eco : economic d=true) (cycles : MicroGate.cycleCheck d.c=true)
    (gen : EndCost.generic (Front.graph d)=true)
    (fw : DTable.testFront d (Tight.dues d) z=true)
    (bw : DTable.testBack d (Tight.dues d) z=true) : PaysSmall c := by
  intro q s b h profs name inj small fit
  let t := terminal s
  let a := t.take c.rows.length
  let f := t.drop c.rows.length
  have cut : t = a++f := (List.take_append_drop _ _).symm
  have same : a.map (token name) = d.label := picked t d name c fit eq
  have non : a ≠ [] := by intro emp;rw [emp] at same;exact ne same.symm
  obtain ⟨P,matchName⟩ := permutation name inj small
  have here : names (move P a)=d.label := by rw [names_move P name matchName,same]
  have long := ends q s b h
  have bounds := eco
  simp only [economic,Bool.and_eq_true,decide_eq_true_eq] at bounds
  obtain ⟨⟨⟨⟨cost,pts⟩,_⟩,_⟩,_⟩ := bounds
  have w := Direct.window d P h long cut non here cost pts
  have ctx : Front.Context (move P a++move P f) := by
    rw [←move_append,←cut]
    exact (Front.context h long).move P
  have hx := DTable.front_ok d z gen fw ctx w.anchor w.named w.size w.startAt
  have hy := backward_ok d z.rate gen (DTable.paidBack d z bw) (w.split ▸ w.law) (w.split ▸ w.apart)
    w.window w.anchor w.named w.size (by rw [←w.split];have := w.full;omega) w.rear
  refine ⟨assign P d z.rate, pay d z.rate P h profs cut here eco cycles ?_ ?_⟩
  · rw [Front.payment,←move_append,←cut] at hx
    have gain : endGain (move P t) = endGain t := by simp [endGain]
    simp only [units_move,score_move] at hx
    exact hx
  · simpa only [EndCost.payment,move_states,List.length_map,cost_move,sameRise] using hy
end Seven.Discount
