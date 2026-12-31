import SevenPlus.EndCode
import SevenPlus.Prior
import SevenPlus.LongScan

namespace Seven.EndCost
open EndNames

def digits (i : Nat) :=
  let z := Index.packed i
  [z%8,z/8%8,z/64%8,z/512%8,z/4096%8,z/32768%8,z/262144%8]

def number (r : Beginnings.Row) := 6*rank r.1+r.2-1

def head (z : Nat) := 2*(z/6)+(z%6==5).toNat

def join (y : List Nat) (full : Bool) (d : Nat) (r : Beginnings.Row) :=
  let x := Beginnings.finalVisit r
  (r.2 != 6 || ((x.drop 1).take 5).contains (y.getD (6-d) 7)) &&
  (!full || (y.take 5).contains (x.getD (d-1) 7))

def previous (node : Nat) (heavy : Bool) : List Nat :=
  let d := if heavy then 3 else 2
  let y := digits (node/2)
  ((Beginnings.Prior.raw y d).filter (join y (node%2==1) d)).map number

def build (n : Nat) (f : Nat → α) : LongScan.Memo α :=
  ⟨Array.ofFn (fun i : Fin n => f i),f⟩

theorem build_eq (n : Nat) (f : Nat → α) : (build n f).read=f := by
  funext i
  simp [build, LongScan.Memo.read]

def reserve (k : Nat) := if k=5 then 6 else k

def raw (v k : Nat) := (Fast.reference (LongScan.cls false) (fun _ => 1) v k).mask
def rawMask := Sole.read (Sole.grid 7 raw) raw
def known (n : Nat) := rawMask (n/2) (if n%2==1 then 6 else 1)
def occupiedBy (z : Nat) := rawMask (z/6) (reserve (z%6+1))
def possible (n : Nat) (b : Bool) :=
  let mask := known n
  (previous n b).filter (fun z => mask &&& occupiedBy z == 0)

def light (_defer : Unit := ()) := build 10080 (fun n => possible n false)
def heavy (_defer : Unit := ()) := build 10080 (fun n => possible n true)
def geometry (b : Bool) := if b then heavy else light

structure Item where
  next : Nat
  mask : Nat
  value : Int
  score : Int
  five : Nat

def item (t : Fast.Table) (z : Nat) : Item :=
  let v := z/6
  let k := z%6+1
  ⟨head z,(t.get v (reserve k)).mask,(t.get v k).pay-(t.unit:Int),
   5*(k:Int)-26,(k==5).toNat⟩

structure Graph where
  unit : Int
  limit : Int
  fixed : Nat
  rows : LongScan.Memo Item
  light : LongScan.Memo (List Item)
  heavy : LongScan.Memo (List Item)

def choices (g : Graph) (node : Nat) (b : Bool) :=
  (if b then g.heavy else g.light).read node

def offers (rows : LongScan.Memo Item) (fixed : Nat) (b : Bool) :=
  build 10080 fun v => ((geometry b).read v).filterMap fun z =>
    let u := rows.read z
    if fixed &&& u.mask = 0 then some u else none

def used (rows : LongScan.Memo Item) : List Beginnings.Row → Nat
  | [] => 0
  | r::rs => (rows.read (number r)).mask ||| used rows rs

def graph (d : Code) : Graph :=
  let t := LongScan.prepared d.c false
  let rows := build 30240 (item t)
  let fixed := used rows d.label
  ⟨d.c.unit,d.c.cap,fixed,rows,offers rows fixed false,offers rows fixed true⟩
end Seven.EndCost
