import SevenPlus.ParallelLists
import SevenPlus.TableW
namespace Seven.Losses137

def budget (m r k : Nat) : Int :=
  if m=2 then
    if r=32 && k≥6 then 72 else
    if r=29 && k≥7 then 72 else
    if k≥10 then 27 else if k=9 then 19 else if k=8 then 12 else -1
  else if r=28 && k≥6 then 72
  else if k<7 then -1
  else
    match r with
    | 19 => if k≥10 then 13 else if k=9 then 9 else if k=8 then 5 else 1
    | 20 | 24 => if k≥10 then 19 else if k=9 then 13 else if k=8 then 7 else 1
    | 23 | 27 => if k≥10 then 20 else if k=9 then 14 else if k=8 then 8 else 2
    | 21 | 25 => if k≥10 then 15 else if k=9 then 9 else if k=8 then 3 else -1
    | _ => if k≥10 then 14 else if k=9 then 8 else if k=8 then 2 else -1

def adequate (c : WholeGate.Code) (full : Int) (k : Nat) :=
  let s := budget c.pieces c.rows k
  decide (c.mixed = true → 0 ≤ s →
       137*(c.unit:Int) < c.unit*((c.rows:Int)+(k:Int)) + full -
       ((k:Int)-(c.pieces:Int)+1)*c.cap-s*c.excess)

def approved (c : WholeGate.Code) := (List.range 17).all (adequate c c.total)
theorem paid : Tables.tableW.all approved = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.Losses137
