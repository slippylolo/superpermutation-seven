import RearFees
import BatchRatesOK
import SevenPlus.LongWalk
namespace Seven.Bell.Reverse
open WholeGate LongScan
private theorem parked (f : Nat → Int) : (park f).read=f := by
  funext i
  simp [park,Memo.read]

private theorem associative (a b c : Int) : combine a (combine b c)=combine (combine a b) c := by
  unfold combine
  split <;> split <;> split <;> split <;> omega

private def raw := Fast.reference (LongScan.cls true) (fun _ => 1)

private def rate (c : Code) (v k : Nat) : Int :=
  if c.mask &&& (raw v k).mask = 0 then payments (fun i=>c.p (LongScan.cls true i)) v k else -1

private theorem nextRate (c : Code) (v k : Nat) :
    rate c v (k+1) = combine (fee c (LongScan.cls true v)) (rate c (Index.turn v) k) := by
  have e : (raw v (k+1)).mask=Fast.bit (LongScan.cls true v) ||| (raw (Index.turn v) k).mask := by
    simp [raw,Fast.reference,Fast.tag]
  simp only [rate,fee,e,Nat.and_or_distrib_left,Nat.or_eq_zero_iff,payments,combine]
  split <;> split <;> split <;> split <;> omega

private theorem first (c : Code) (v : Nat) : rate c v 1=fee c (LongScan.cls true v) := by
  have zeroRate : rate c (Index.turn v) 0=0 := by simp [rate,raw,Fast.reference,payments]
  rw [nextRate,zeroRate]
  unfold combine fee
  split <;> split <;> omega
private theorem nextTwo (c : Code) (v k : Nat) :
    rate c v (k+2)=combine (fee c (LongScan.cls true v)) (rate c (Index.turn v) (k+1)) :=
  nextRate c v (k+1)

private def total (c : Code) (v k : Nat) :=
  if k=0 then -(c.unit:Int)-1 else rate c v k - c.unit

def reference (c : Code) :=
  Sprint.grid fun v k =>
    let r := (LongScan.table c true).get v k
    if k=0 ∨ c.mask &&& r.mask ≠ 0 then -(c.unit:Int)-1 else (r.pay:Int)-c.unit

private theorem bills (c : Code) (v k : Nat) :
    (Fast.reference (LongScan.cls true) c.p v k).pay=payments (fun i=> c.p (LongScan.cls true i)) v k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp only [Fast.reference,payments,ih]

private theorem table_eq (c : Code) : reference c = Sprint.grid (total c) := by
  unfold reference
  apply congrArg Sprint.grid
  funext v k
  simp only [LongScan.table,info,bills]
  by_cases z : k=0
  · simp [z,total]
  by_cases free : c.mask &&& (Fast.reference (LongScan.cls true) (fun _ => 1) v k).mask=0
  · simp [free,z,total,rate,raw]
  · simp [free,z,total,rate,raw];omega

private theorem charge (c : Code) (v : Nat) (x : Array Int) :
    emit (park (fee c)) c.unit v x = seven (total c) v x := by
  simp only [emit,parked,arcs,cache_eq,arc,seven,total,Nat.reduceEqDiff,↓reduceIte,Nat.reduceAdd,first,nextTwo,associative]

private theorem size_schedule (c : Code) (n : Nat) :
    (schedule (park (fee c)) c.unit n).size=7*n := by
  induction n with
  | zero => simp [schedule]
  | succ n ih => simp only [schedule,charge,seven,Array.size_push,ih];omega

private theorem seven_item (f : Nat → Nat → α) (a : Array α) (k i : Nat) (size : a.size=7*k)
    (pre : a[i]?=if i<7*k then some (f (i/7) (i%7)) else none) :
    (seven f k a)[i]?=if i<7*(k+1) then some (f (i/7) (i%7)) else none := by
  simp only [seven,Array.getElem?_push,Array.size_push,size,pre]
  repeat' first | split | omega | congr 2

private theorem item_schedule (c : Code) (k i : Nat) :
    (schedule (park (fee c)) c.unit k)[i]? =
      if i<7*k then some (total c (i/7) (i%7)) else none := by
  induction k with
  | zero => simp [schedule]
  | succ n ih => rw [schedule,charge];exact seven_item _ _ _ _ (size_schedule c n) ih

private theorem gathered (p : Memo Int) (u : Int) (start n : Nat) :
    gather p u (schedule p u start) start n = schedule p u (start+n) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [gather,←schedule,ih,show start+1+n=start+(n+1) by omega]

private theorem assembled (c : Code) :
    rearTolls c = schedule (park (fee c)) c.unit 5040 :=
  gathered _ _ 0 5040

theorem frontier (c : Code) : rearTolls c = reference c := by
  rw [table_eq]
  apply Array.ext_getElem?
  intro i
  simp only [assembled,item_schedule,Sprint.grid,Array.getElem?_ofFn]
  rfl
end Seven.Bell.Reverse
namespace Seven.Bell
theorem rearTolls_eq (c : WholeGate.Code) :
    rearTolls c = Sprint.grid (fun v k =>
      let r := (LongScan.table c true).get v k
      if k=0 ∨ c.mask &&& r.mask ≠ 0 then -(c.unit:Int)-1 else (r.pay:Int)-c.unit) :=
  Reverse.frontier c
end Seven.Bell
