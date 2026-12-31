import SevenPlus.ScopedLoss
import SevenPlus.FrontTrace
import SevenPlus.ExtendB137
import SevenPlus.ExtendFW
import SevenPlus.ExtendGate

namespace Seven.Extend
open Direct Prefix Reflection ClassTree EndNames

def check (d : Code) : Bool := economic d && ExtendFront.valid d && ExtendBack.check d 4

theorem check_ok (ends : LongEnds) (c : Beginnings.Scopes.Scope) (d : Code)
    (kind : c.kind=.extend) (eq : c.rows=d.label) (ne : d.label≠[]) (ok : check d=true) : PaysSmall c := by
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
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨eco,fw⟩,bw⟩ := ok
  have bounds := eco
  simp only [economic,Bool.and_eq_true,decide_eq_true_eq] at bounds
  obtain ⟨⟨⟨⟨⟨cost,pts,_⟩,_⟩,_⟩,_⟩,_⟩ := bounds
  have w := Direct.window d P h long cut non here cost pts
  have ctx : Front.Context (move P a++move P f) := by
    rw [←move_append,←cut]
    exact (Front.context h long).move P
  have len : c.rows.length < t.length := by simpa [kind,t] using fit.2
  have ext : d.cost < units (move P a++move P f) := by
    have many : 0 < f.length := by simp only [f,List.length_drop];omega
    rw [←w.size,←move_append,units_move,units_move]
    have h := EndCost.unitsPlus a f
    unfold units at *
    omega
  have hx := ExtendFront.valid_ok d fw ctx w.anchor w.named w.size ext w.startAt
  have hy := ExtendBack.check_ok d 4 bw (w.split ▸ w.law) (w.split ▸ w.apart)
    w.window w.anchor w.named w.size (by rw [←w.split];have := w.full;omega) w.rear
  refine ⟨assign P d, pay d P h profs cut here eco ?_ ?_⟩
  · rw [Front.payment,←move_append,←cut] at hx
    have gain : endGain (move P t) = endGain t := by simp [endGain]
    rw [gain,units_move,units_move] at hx
    exact hx
  · simpa only [EndCost.payment,move_states,List.length_map,cost_move] using hy
end Seven.Extend
