import PatronFront
namespace Seven.Patron
open Scale Direct Prefix Reflection ClassTree EndNames Discount

theorem paid (ends : LongEnds) (c : Beginnings.Scopes.Scope) (d : Code)
    (hne : d.label≠[]) (eco : Discount.economic d=true) (cyc : MicroGate.cycleCheck d.c=true)
    (gen : EndCost.generic (Front.graph d)=true)
    (back : DTable.testBack d (Tight.dues d) (DTable.simple d d.c.score)=true)
    (front : test d (Tile.book d) c.rows=true) : PaysSmall c := by
  intro q s b h profs name inj small fit
  let t := terminal s
  let p := t.take c.rows.length
  let f := t.drop c.rows.length
  let a := p.take d.label.length
  let y := p.drop d.label.length
  have split : p=a++y := (List.take_append_drop _ _).symm
  have cut : t = a++(y++f) := by rw [←List.append_assoc,←split];exact (List.take_append_drop _ _).symm
  have same : p.map (token name) = c.rows := picked t {d with label:=c.rows} name c fit rfl
  have eq : c.rows.take d.label.length=d.label := of_decide_eq_true (Bool.and_eq_true_iff.mp front).1
  have matchA : a.map (token name)= d.label := by rw [show a=p.take d.label.length from rfl,List.map_take,same,eq]
  have non : a ≠ [] := by intro e;rw [e] at matchA;exact hne matchA.symm
  obtain ⟨P,matchName⟩ := permutation name inj small
  have here : names (move P a)=d.label := by rw [names_move P name matchName,matchA]
  have whole : names (move P a ++ move P y)=c.rows := by rw [←move_append,←split,names_move P name matchName,same]
  have long := ends q s b h
  have bounds := eco
  simp only [Discount.economic,Bool.and_eq_true,decide_eq_true_eq] at bounds
  obtain ⟨⟨⟨⟨cost,pts⟩,_⟩,_⟩,_⟩ := bounds
  have w := Direct.window d P h long cut non here cost pts
  have ctx : Front.Context ((move P a++move P y)++move P f) := by
    rw [List.append_assoc,←move_append,←move_append,←cut]
    exact (Front.context h long).move P
  let z := DTable.simple d d.c.score
  have hx := Patron.front d gen front ctx w.anchor here whole w.size
  have hy := Discount.backward_ok d z.rate gen (DTable.paidBack d z back) (w.split ▸ w.law) (w.split ▸ w.apart)
    w.window w.anchor w.named w.size (by rw [←w.split];have := w.full;omega) w.rear
  exfalso
  refine h.2.2.2.2.2.reject _ _ cut _ (Discount.pay d z.rate P h profs cut here eco cyc ?_ ?_)
  · rw [List.append_assoc,←move_append,Front.payment,←move_append,←cut] at hx
    simp only [units_move,score_move] at hx
    exact hx
  · simpa only [EndCost.payment,move_states,List.length_map,cost_move,sameRise] using hy
end Seven.Patron
