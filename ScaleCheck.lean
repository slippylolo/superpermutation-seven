import SevenPlus.ScopedLoss
import SevenPlus.FrontTrace
import ScaleBack
import ScaleFront
import ScaleGate
import ScaleData

namespace Seven.Scale
open Direct Prefix Reflection ClassTree EndNames

theorem sameRise (P : Rename.Perm) (b t : List Row) : actual (move P b) (move P t) = actual b t := by
  have eq : hasRise (move P b) (move P t) = hasRise b t := by
    unfold hasRise
    rw [charged_move]
  unfold actual
  rw [eq]

def check (d : Code) (r : Rate) (k : Nat) : Bool :=
  Extend.economic d && ScaleFront.valid d r k && ScaleBack.check d r k

theorem check_ok (ends : LongEnds) (c : Beginnings.Scopes.Scope) (d : Code)
    (eq : c.rows=d.label) (ne : d.label≠[]) (ok : check d r k=true) : PaysSmall c := by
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
  simp only [Extend.economic,Bool.and_eq_true,decide_eq_true_eq] at bounds
  obtain ⟨⟨⟨⟨⟨cost,pts,_⟩,_⟩,_⟩,_⟩,_⟩ := bounds
  have w := Direct.window d P h long cut non here cost pts
  have ctx : Front.Context (move P a++move P f) := by
    rw [←move_append,←cut]
    exact (Front.context h long).move P
  have hx := ScaleFront.valid_ok d fw ctx w.anchor w.named w.size w.startAt
  have hy := ScaleBack.check_ok d r k bw (w.split ▸ w.law) (w.split ▸ w.apart)
    w.window w.anchor w.named w.size (by rw [←w.split];have := w.full;omega) w.rear
  refine ⟨assign P d r, pay d r P h profs cut here eco ?_ ?_⟩
  · rw [Front.payment,←move_append,←cut] at hx
    have gain : endGain (move P t) = endGain t := by simp [endGain]
    simp only [units_move,score_move] at hx
    exact hx
  · simpa only [EndCost.payment,move_states,List.length_map,cost_move,sameRise] using hy
end Seven.Scale
