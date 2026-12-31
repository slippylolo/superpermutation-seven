import ZipLift
namespace Seven.PositiveBridge.High.Zip
def funded (f : WholeGate.Code) :=
  if f.score=0 then true else
  let t := Sole.stored (Fast.table f.unit f.cap (Fast.tag f.p ∘ Quick.klass) (floorPrice f))
  enough t || ((List.range 5040).all fun v => Fast.scan t 0 720 v 0 0 0)
def expense (c : WholeGate.Code) :=
  Sprint.payable c && c.excess == 0 && funded c &&
    decide ((137:Int)*c.unit + c.cap < (c.unit:Int)*(c.rows+1) + c.total + c.score)

theorem funded_ok (ok : funded c) : saves c := by
  simp only [funded,Quick.klass_eq] at ok
  unfold saves
  split
  · rfl
  rename_i a
  rw [ite_eq_right a] at ok
  rcases Bool.or_eq_true_iff.mp ok with yes|yes
  · exact enough_ok _ yes
  · exact yes

theorem expense_ok (ok : expense c) : direct c := by
  simp only [expense,direct,Bool.and_eq_true] at *
  exact ⟨⟨ok.1.1,funded_ok ok.1.2⟩,ok.2⟩

def early (cs : List WholeGate.Code) :=
  initial 142 27 27 (book cs) && Tables.parallelLists cs expense
theorem early_ok (h : early cs) : lowTest cs := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  exact ⟨walks (attempted a),List.all_eq_true.mpr (fun c e=>
    expense_ok (List.all_eq_true.mp (Tables.checkedLists _ _ b) c e))⟩

def regular (c : WholeGate.Code) :=
  (Sprint.payable c || c.payable) && c.excess == 0 &&
    decide ((137:Int)*c.unit + c.cap < (c.unit:Int)*(c.rows+1) + c.total)
def high (cs : List WholeGate.Code) :=
  initial 43 8 135 (book cs) && Tables.parallelLists cs regular
theorem high_ok (h : high cs) : (covered 43 8 (book cs) && cs.all good)=true := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨walks (attempted a),List.all_eq_true.mpr ?_⟩
  intro c m
  have x:=List.all_eq_true.mp (Tables.checkedLists _ _ b) _ m
  simp only [regular,good,Bool.and_eq_true] at x ⊢
  refine ⟨⟨?_,x.1.2⟩,x.2⟩
  rcases Bool.or_eq_true_iff.mp x.1.1 with yes | yes
  · exact Sprint.sound c yes
  · exact yes
end Seven.PositiveBridge.High.Zip
