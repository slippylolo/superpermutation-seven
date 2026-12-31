import SevenPlus.EndGraph
namespace Seven.EndCost
open EndNames
abbrev Memo := LongScan.Memo

def positive (g : Graph) (next : Nat → Nat → Int → Bool) (u : Nat) (s : Int) (r : Item) : Bool :=
  let y := s+r.value
  decide (y ≤ 0) || (u &&& r.mask != 0) ||
    (decide (y ≤ g.limit) && next r.next (u ||| r.mask) y)

def earns (x y : Item) := decide (y.value ≤ x.value)

def ordered (g : Graph) : Memo (List Item) :=
  build 10080 fun v => (choices g v false).mergeSort earns

@[specialize] def rises (g : Graph) (next : Nat → Nat → Int → Bool)
    (u : Nat) (s : Int) : List Item → Bool
  | [] => true
  | r::rs =>
    if s+r.value ≤ 0 then true
    else positive g next u s r && rises g next u s rs

def extend (g : Graph) (m : Memo (List Item)) : Nat → Nat → Nat → Int → Bool
  | 0 => fun _ _ _ => true
  | k+1 => fun v u s => rises g (extend g m k) u s (m.read v)

def generic (g : Graph) : Bool :=
  let menu := ordered g
  decide (0 ≤ g.limit ∧ g.limit ≤ g.unit) &&
    (List.range 30240).all (fun z => positive g (extend g menu 137) g.fixed 0 (g.rows.read z))

def envelope (h : Nat → Int) : List Item → Int
  | [] => 0
  | r::rs => max (r.value+h r.next) (envelope h rs)

def ceilings (g : Graph) : Nat → Memo Int
  | 0 => build 10080 (fun _ => g.limit)
  | k+1 =>
    let h := ceilings g k
    build 10080 (fun z => min (h.read z) (envelope h.read (choices g z false)))

structure Step where
  top : Int
  cash : Int
  drift : Int
  cost : Nat
  next : Nat
  five : Nat
  mask : Nat

def step (g : Graph) (h : Nat → Int) (b : Bool) (r : Item) : Step :=
  let f := if b then g.unit else 0
  ⟨min g.limit (r.value+h r.next)-f,r.value-f,r.score-(if b then 26 else 0),
   if b then 2 else 1,r.next,r.five,r.mask⟩

def desc (x y : Step) := decide (y.top ≤ x.top)

def menus (g : Graph) (h : Nat → Int) : Memo (List Step) :=
  build 10080 fun z =>
    ((choices g z false).map (step g h false) ++
     (choices g z true).map (step g h true)).mergeSort desc

def stop (d : Code) (n : Nat) (s D : Int) : Bool :=
  let A := 137-(n:Int)
  let w := D-38-A
  decide (w < 0 ∨ w%5≠0 ∨ (A<6 ∧ w≠0) ∨ s ≤ d.x-(d.c.excess:Int)*A)

abbrev Follow := Nat → Nat → Int → Int → Nat → Nat → Bool

def shortBound (n : Nat) : Nat :=
  if n < 6 then 0 else if n < 10 then 2 else if n < 14 then 4
  else if n < 17 then 6 else if n < 21 then 8 else if n < 25 then 10
  else if n < 28 then 12 else 14

def rawBound (n : Nat) := 4*(n:Int) - 5*((14*(n/28)+shortBound (n%28):Nat):Int)

def budgetBound : Nat → Int
  | 0 => 0
  | k+1 => max (budgetBound k) (rawBound (k+1))

def budget := build 138 budgetBound

def good (d : Code) (n f : Nat) (D : Int) :=
  decide (D ≤ d.ceiling ∧ (f:Int) ≤ d.ceiling-38 ∧ n+f ≤ 137 ∧
    38+f ≤ D+budget.read (137-n-f))

@[specialize] def runSteps (d : Code) (threshold : Int) (go : Follow)
    (must : Bool) (u : Nat) (s D : Int) (n f : Nat) : List Step → Bool
  | [] => true
  | r::rs =>
    if s+r.top ≤ threshold then true
    else
      let y := D+r.drift
      let m := n+r.cost
      let a := f+r.five
      ((must && r.cost !=2) || !(good d m a y) || (u &&& r.mask != 0) ||
        go r.next (u ||| r.mask) (s+r.cash) y m a) &&
        runSteps d threshold go must u s D n f rs

def walk (d : Code) (mm : Memo (List Step)) (threshold : Int) : Nat → Bool → Follow
  | 0 => fun _ _ _ s D n _ => stop d n s D
  | k+1 => fun b z u s D n f => stop d n s D &&
      runSteps d threshold (walk d mm threshold k false) b u s D n f (mm.read z)

def first (xs : List Beginnings.Row) := head (number (xs.headD ([],0)))
def count (xs : List Beginnings.Row) := (xs.filter (fun r=>r.2==5)).length

def test (d : Code) (g : Graph) (rounds : Nat) :=
  let h := ceilings g rounds
  let mm := menus g h.read
  walk d mm (d.x-(d.c.excess:Int)*(d.ceiling-38)) 137 d.heavy
    (first d.label) g.fixed 0 (d.ceiling+d.offset) d.cost (count d.label)

def valid (d : Code) :=
  let g := graph d
  generic g && test d g 4
end Seven.EndCost
