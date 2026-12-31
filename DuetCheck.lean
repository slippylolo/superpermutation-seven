import DuetRead
import DuetLines

namespace Seven.PositiveBridge.Second
open ClassTree Prefix Cuts.Early.Interval

def base (d : Triple) :=
  ((List.range 720).all fun k => (!(trial.mask.testBit k || d.g.mask.testBit k)) || d.c.p k == 0) &&
    decide ((d.unit:Int)*(120-(d.g.count:Int))+2*d.allow < d.c.total) && LinePay.check d

def quick (d : Triple) :=
  checkNum LinePay.lines trial.mask d.g.mask d.unit d.g.count d.allow d.c.numbers

theorem quick_ok : quick d = base d := rfl

def ArmAndRoute (d : Triple) : Prop :=
  ∀ j a, trial.fixed j → Describes d.g a →
    (∀ v, Cuts.good v → atMostOne cls j v → atMostOne cls (states a) v →
      Payment.value d.price v ≤ d.unit * Cuts.charge v) ∧
    (∀ l r, Dense.Valid (l++a++r) → atMostOne cls j (states (l++a++r)) →
      surplus d.price d.unit l + surplus d.price d.unit r ≤ 2*(d.allow : Int))

theorem paid (d : Triple) (ok : base d=true) (paths : ArmAndRoute d)
    (fixed : trial.fixed j) (cost : cycleCost j=17) (desc : Describes d.g a) :
    Duet j a d.price d.unit d.allow := by
  simp only [base,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨zero,strict⟩,line⟩ := ok
  obtain ⟨str,arm⟩ := paths _ _ fixed desc
  refine ⟨by omega,?_,LinePay.lineOK d line fixed desc,str,arm,?_⟩
  · intro c hit
    have z := zero _ (List.mem_range.mpr (Index.cId_lt c))
    have h : (trial.mask.testBit (Index.cId c) || d.g.mask.testBit (Index.cId c))=true := by
      rcases hit with u|v
      · simp [(fixed _).mpr u]
      · simp [(desc.mask _).mpr v]
    change d.c.p (Index.cId c) = 0
    simpa [h] using z
  · rw [cost,← desc.count,Triple.price,d.c.full]
    exact strict

def Slots (gs : Array Group) (P : Triple → Prop) (a b : Nat) :=
  ∀ (i : Nat) g, a ≤ i → i < b → gs[i]? = some g → ∃ d, d.g = g ∧ P d

theorem splice (left : Slots gs P a b) (right : Slots gs P b c) :
    Slots gs P a c := by
  intro i g le lt m
  by_cases h : i < b
  · exact left _ _ le h m
  · exact right _ _ (by omega) lt m

theorem ofPage (begin count : Nat) {P : Triple → Prop}
    (h : ∀ d ∈ read gs x begin count s, P d) : Slots gs P begin (begin+count) := by
  intro i g le lt m
  obtain ⟨d,hd,eq⟩ := located (x:=x) (src:=s) le lt m
  exact ⟨d,eq,h d hd⟩

theorem groupPaid (gs : Array Group) (size : gs.size = n)
    (p : Slots gs (fun d => base d = true ∧ ArmAndRoute d) 0 n) :
    PaidGroups gs := by
  intro i g m j a fixed cost _ desc
  have le : i < gs.size := by
    by_cases le : i < gs.size
    · exact le
    · simp [le] at m
  obtain ⟨d,eq,b,route⟩ := p i g (by omega) (by omega) m
  exact ⟨_,_,_,paid d b route fixed cost (eq.symm ▸ desc)⟩

end Seven.PositiveBridge.Second
