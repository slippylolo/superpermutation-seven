import SevenPlus.Reference
namespace Seven.Sole

structure Card where
  rows : List Fast.Row
  maximum : Nat
  prices : Array Nat

def Card.p (c : Card) (i : Nat) := c.prices[i]?.getD 0

def grid (n : Nat) (f : Nat → Nat → α) : Array (Array α) :=
  Array.ofFn fun i : Fin 5040 => Array.ofFn fun j : Fin n => f i j

def read (a : Array (Array α)) (f : Nat → Nat → α) (i j : Nat) : α :=
  if h : i < a.size then
    if h' : j < a[i].size then a[i][j] else f i j
  else f i j

theorem read_eq (n : Nat) (f : Nat → Nat → α) : read (grid n f) f = f := by
  funext i j
  simp [read,grid]

def stored (t : Fast.Table) : Fast.Table :=
  let succs := grid 5 t.next
  let rows := grid 7 t.get
  {t with next := read succs t.next, get := read rows t.get}

theorem stored_eq (t : Fast.Table) : stored t = t := by simp [stored,read_eq]

def mask : List Fast.Row → Nat
  | [] => 0
  | r::rs => (Fast.reference Index.cls (fun _ => 1) r.1 r.2).mask ||| mask rs

def valid (c : Card) : Bool :=
  let a := mask c.rows
  let t := stored (Fast.table 100000 c.maximum Index.cls c.p)
  decide (c.maximum ≤ 100000) &&
  decide (13600000 + c.maximum < ((List.range 720).map c.p).sum + 100000*(c.rows.length+1)) &&
  (List.range 720).all (fun i => (c.p i == 0) == a.testBit i) &&
  (List.range 5040).all (fun i => Fast.scan t 0 720 i 0 0 0)

end Seven.Sole
