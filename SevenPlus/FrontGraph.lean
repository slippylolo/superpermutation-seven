import SevenPlus.EndGraph

namespace Seven.Front
open EndCost EndNames

def exitNode (z : Nat) :=
  2*rank (Beginnings.turn (digits (z/6)) (z%6))+(z%6==5).toNat

def finalNode (rs : Pattern) : Nat :=
  match rs.getLast? with
  | none => 0
  | some r => exitNode (number r)

def candidates (x : List Nat) (d : Nat) : Pattern :=
  (Beginnings.orders (d+1) (x.take d ++ x.drop 6)).flatMap fun p =>
    [1,2,3,4,5,6].map fun k => ((x.take 6).drop d ++ p,k)

def join (x : List Nat) (full : Bool) (d : Nat) (r : Beginnings.Row) :=
  (!full || ((x.drop 1).take 5).contains (r.1.getD (6-d) 7)) &&
  (r.2 != 6 || (r.1.take 5).contains (x.getD (d-1) 7))

def next (node : Nat) (heavy : Bool) : List Nat :=
  let d := if heavy then 3 else 2
  let x := digits (node/2)
  ((candidates x d).filter (join x (node%2==1) d)).map number

def known (v : Nat) :=
  if v%2==1 then rawMask (Index.turn (v/2)) 6 else rawMask (v/2) 1

def possible (n : Nat) (b : Bool) :=
  let mask := known n
  (next n b).filter (fun z => mask &&& occupiedBy z == 0)

def light (_defer : Unit := ()) := build 10080 (fun n => possible n false)
def heavy (_defer : Unit := ()) := build 10080 (fun n => possible n true)
def geometry (b : Bool) := if b then heavy else light

def item (t : Fast.Table) (z : Nat) : Item :=
  { EndCost.item t z with next := exitNode z }

def offers (rows : LongScan.Memo Item) (fixed : Nat) (b : Bool) :=
  build 10080 fun v => ((geometry b).read v).filterMap fun z =>
    let u := rows.read z
    if fixed &&& u.mask = 0 then some u else none

def graph (d : Code) : Graph :=
  let t := LongScan.prepared d.c false
  let rows := build 30240 (item t)
  let fixed := used rows d.label
  ⟨d.c.unit,d.c.cap,fixed,rows,offers rows fixed false,offers rows fixed true⟩
end Seven.Front
