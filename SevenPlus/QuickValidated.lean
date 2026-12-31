import SevenPlus.QuickRows
import SevenPlus.QuickValid
namespace Seven.SwiftArms
open LongScan

theorem payBound_eq (t : Fast.Table) (g : Memo Int) (mask v k : Nat) (cap : Int) :
    payBound g (-(t.unit:Int)) cap (rows t mask v k) =
      min cap (bound t mask g.read v k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rows,bound]; split
    · simp only [payBound,ih]; split <;> omega
    · exact ih

theorem high_eq (t : Fast.Table) (mask k : Nat) :
    (high t mask k).read = (ceilings t mask k).read := by
  unfold high
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [quickCap,ceilings,cache_eq,ih,payBound_eq]

theorem fast2 (c : WholeGate.Code) (q : Task) (k : Nat)
    (ok : swift c q best (Thunk.mk fun _ => backMenu b c.mask hb)
      (Thunk.mk fun _ => frontMenu f c.mask hf) k=true) :
    test c q best b f hb hf (menus f c.mask hf) k=true :=
  tested c q k _ _
    ((congrArg Memo.read (lazy_eq _)).trans (back_eq _ _ _))
    ((congrArg Memo.read (lazy_eq _)).trans (front_eq _ _ _)) ok
theorem speed_sound (c : WholeGate.Code) (r : Lead.Record) (ok : speed c r=true) : LongScan.valid c r=true := by
  simp only [speed,high_eq,Bool.and_eq_true] at ok
  simp only [LongScan.valid,LongScan.auto,Bool.and_eq_true]
  exact ⟨⟨ok.1.1,fast2 _ _ _ ok.1.2⟩,fast2 _ _ _ ok.2⟩

theorem checkSpeed (cs : List WholeGate.Code) (ok : cs.all (Tables.whichPath speed)=true) :
    cs.all Tables.paths=true := by
  apply List.all_eq_true.mpr
  intro c hit
  have yes := List.all_eq_true.mp ok c hit
  unfold Tables.paths Tables.whichPath at *
  cases h : Lead.records[c.pieces]? with
  | none => simp [h] at yes
  | some r =>
    simp only [h,Bool.and_eq_true] at yes ⊢
    exact ⟨yes.1,speed_sound c r yes.2⟩
end Seven.SwiftArms
