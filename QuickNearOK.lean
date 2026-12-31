import QuickNear
import BatchRatesOK
namespace Seven.LowLoss.Near
open Sprint LongScan WholeGate

def rate (c : Code) (b v k : Nat) :=
  if k=0 then Charge.mk 0 b else costs c v k
def schedule (c : Code) (b : Nat) : Nat → Array Charge
  | 0 => Array.emptyWithCapacity 35280
  | n+1 => fill c b n (schedule c b n)

private theorem assoc (x y z : Charge) : add x (Seven.LowLoss.Near.add y z)=add (Seven.LowLoss.Near.add x y) z := by
  simp only [add,Nat.add_assoc]

private theorem initial (c : Code) (v : Nat) :
    costs c v 1 = weigh c (Quick.klass v) := by
  have e : ∀ x, add x ⟨0,0⟩=x := by intro x;cases x;rfl
  exact e (weigh c (Quick.klass v))

private theorem nextTwo (c : Code) (v k : Nat) :
    costs c v (k+2)=add (weigh c (Quick.klass v)) (costs c (Index.turn v) (k+1)) := by
  rw [show k+2=k+1+1 from rfl,costs]
  rfl

private theorem charge (c : Code) (b v : Nat) (x : Array Charge) :
    fill c b v x = Bell.seven (rate c b) v x := by
  simp only [fill,Bell.arcs,cache_eq,Bell.arc,Bell.seven,rate,Nat.reduceEqDiff,↓reduceIte,
    initial,nextTwo,Nat.reduceAdd,assoc]

private theorem gathered (c : Code) (b start n : Nat) :
    gather c b (schedule c b start) start n = schedule c b (start+n) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => rw [gather,←schedule,ih,show start+1+n=start+(n+1) by omega]

private theorem assembled (c : Code) (b : Nat) :
    quickGrid c b = schedule c b 5040 := gathered _ _ 0 5040

private theorem size_schedule (c : Code) (b n : Nat) :
    (schedule c b n).size=7*n := by
  induction n with
  | zero => simp [schedule]
  | succ n ih => simp only [schedule,charge,Bell.seven,Array.size_push,ih];omega

private theorem seven_item (f : Nat → Nat → α) (a : Array α) (k i : Nat) (size : a.size=7*k)
    (pre : a[i]?=if i<7*k then some (f (i/7) (i%7)) else none) :
    (Bell.seven f k a)[i]?=if i<7*(k+1) then some (f (i/7) (i%7)) else none := by
  simp only [Bell.seven,Array.getElem?_push,Array.size_push,size,pre]
  repeat' first | split | omega | congr 2

private theorem item_schedule (c : Code) (b k i : Nat) :
    (schedule c b k)[i]?=if i<7*k then some (rate c b (i/7) (i%7)) else none := by
  induction k with
  | zero => simp [schedule]
  | succ n ih => rw [schedule,charge];exact seven_item _ _ _ _ (size_schedule c b n) ih

theorem quickGrid_eq (c : Code) (b : Nat) : quickGrid c b = grid (rate c b) := by
  apply Array.ext_getElem?
  intro i
  simp only [assembled,item_schedule,Sprint.grid,Array.getElem?_ofFn]
  rfl

theorem flash_eq (c : Code) (stop : Nat) (accept) :
    flash c stop accept=checkUpTo c stop accept := by
  simp only [flash,checkUpTo,setup,quickGrid_eq,show rate c 7=entry c from rfl]
end Seven.LowLoss.Near
