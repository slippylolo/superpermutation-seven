import PrimaryCard
import MaskClock
namespace Seven.Forest.Bill
open WholeGate
abbrev entry := WholeGate.Code
def field (d : EndNames.Code) : Prop :=
  d.cost = EndNames.weight d.label ∧ d.ceiling+d.offset=EndNames.height d.label ∧ d.c.mask=EndNames.mask d.label

def tally (c : @&entry) (flags : @& Array Bool) : Nat → Nat → Option Nat
  | 0,v => some v
  | i+1,v =>
    let y := c.p i
    if y==0 || !RapidCycles.flag flags i then tally c flags i (v+y) else none

theorem tally_ok {c : entry} {n v w : Nat} (low : n≤720) (h : tally c (RapidCycles.flags c.mask) n v = some w) :
    ((List.range n).map c.p).sum + v = w ∧
    (List.range n).all (fun i => !c.mask.testBit i || c.p i == 0) = true := by
  induction n generalizing v with
  | zero => simpa [tally] using h
  | succ n ih =>
    simp only [tally] at h
    split at h
    next allowed =>
      obtain ⟨e,ok⟩ := ih (by omega) h
      simp only [RapidCycles.lookup,show n<720 by omega,decide_true,Bool.true_and] at allowed
      rw [List.range_succ]
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil,List.all_append,List.all_cons,List.all_nil,ok,Bool.true_and,Bool.and_true]
      exact ⟨by omega, by rw [Bool.or_comm]; exact allowed⟩
    next no => cases h

def payFlags (d : EndNames.Code) (flags : Array Bool) :=
  match tally d.c flags 720 0 with
  | some v => decide ((d.c.unit:Int)*d.cost+(v:Int) > (d.c.unit:Int)*137 + d.x)
  | none => false

def pay (d : EndNames.Code) := payFlags d (RapidCycles.flags d.c.mask)

theorem pay_ok (f : field d) (h : pay d=true) : Primary.cash d=true := by
  unfold pay payFlags at h
  split at h
  next v hv =>
    obtain ⟨xs,ok⟩ := tally_ok (by omega) hv
    have t : d.c.total=v := by unfold WholeGate.Code.total;omega
    unfold Primary.cash
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨⟨⟨f.1,f.2.1⟩,f.2.2⟩,ok⟩,by rw [t];exact of_decide_eq_true h⟩
  next => cases h
end Seven.Forest.Bill
namespace Seven.Forest.Bill
open EndNames
def issue (u : Pattern) (code : Nat) (v : Array Nat) : Code :=
  let r := code/1000%1000
  let maximum := if r=0 then 76800 else 59000+(r/10%10)*4500
  let adjustment : Int := if r=0 then -85000 else (10000*(r%10)+75000*(r/100):Nat)-70000
  let subsidy := if code≥1500000000 then 24400 else 26000
  let c : WholeGate.Code :=
    ⟨0,u.length,subsidy,fastMask u,false,false,100000,maximum,0,v⟩
  let w := weight u
  ⟨c,u,w,0,5*((u.map Prod.snd).sum:Nat)-26*w,adjustment,false⟩


theorem issue_label (r : Pattern) (n a) : (issue r n a).label = r := rfl
theorem issue_field (r : Pattern) (n a) : field (issue r n a) :=
  ⟨rfl,Int.add_zero _, fastMask_eq _⟩
end Seven.Forest.Bill
