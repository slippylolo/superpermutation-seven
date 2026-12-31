import SevenPlus.DirectCheck

namespace Seven.Trunk
open Beginnings.Scopes EndNames Reflection

theorem sub (a b : Scope) (ok : PaysSmall a) (whole : a.kind = .whole)
    (pref : a.rows.IsPrefix b.rows) : PaysSmall b := by
  intro q s z h profs f inj small fit
  have old : a.applies ((Prefix.terminal s).map (Prefix.token f)) :=
    ⟨pref.trans fit.1,by simp [whole]⟩
  obtain ⟨p,pass⟩ := ok q s z h profs f inj small old
  exact (h.2.2.2.2.2.reject _ _ (List.take_append_drop _ _).symm p pass).elim

theorem one (ends : LongEnds) (d : Code) (ok : Direct.check d = true)
    (ne : d.label ≠ []) (a : Scope) (h : d.label.IsPrefix a.rows) : PaysSmall a :=
  sub ⟨d.label,.whole⟩ a (Direct.check_ok ends _ _ rfl ne ok) rfl h

end Seven.Trunk

namespace Seven.Trunk
open Beginnings.Scopes EndNames Reflection

def valid (ds : List Code) : Bool :=
  ds.all (fun d => decide (d.label ≠ []) && Direct.check d)

def covers (ds : List Code) (a : Scope) : Bool :=
  ds.any (fun d => decide (d.label.IsPrefix a.rows))

theorem valid_ok (ends : LongEnds) (ds : List Code)
    (ok : valid ds = true) (a : Scope) (h : covers ds a = true) : PaysSmall a := by
  obtain ⟨d,mem,pref⟩ := List.any_eq_true.mp h
  have bounds := List.all_eq_true.mp ok d mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at bounds
  exact one ends d bounds.2 bounds.1 a (of_decide_eq_true pref)

end Seven.Trunk
