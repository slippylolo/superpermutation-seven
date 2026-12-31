import Stride
namespace Seven.ReverseArm
open EndNames EndCost Tight Tile

def shift (v k : Nat) := (v/6)*6+(v+k)%6
def pivot (q : Tight.Arc) := shift q.idx q.width
def flip (s : Tags) : Tags := ⟨s.f,s.e,s.d,s.c,s.b,s.a⟩
def marks (_defer : Unit := ()) := build 5040 fun v => flip (Tight.read classes v)
def heads (v : Nat) : Six :=
  let g (k : Nat) := 2*(shift v k)
  ⟨g 5,g 4,g 3,g 2,g 1,2*v+1⟩
def picks (_defer : Unit := ()) := build 5040 heads

def group (v w : Nat) : Group := ⟨v,w,Tight.read marks v,Tight.read picks v⟩
def pack (xs : List Tight.Arc) : List Group :=
  (xs.map pivot).eraseDups.map fun v =>
    group v (xs.foldl (fun n q => if pivot q==v then max n q.width else n) 0)

def make (b : Bool) := build 10080 fun v =>
  pack (Tight.read (DTable.catalog false b) v)
def light (_defer : Unit := ()) := make false
def heavy (_defer : Unit := ()) := make true
def choices (b : Bool) := if b then heavy else light

@[always_inline] def due (p : Six) (w : Nat) :=
  if w=6 then p.f else p.f - p.read (6-w)

abbrev Action := Nat → Nat → Nat → Board → Board
@[specialize] def down (go : Action) (p : @& Six) (g : @& Group) (s : Nat) : Nat → Board → Board
 | 0,u => u
 | k+1,u =>
    let y := due p (k+1)
    if y < s then change u g.cls (k+1) false else
    let z := go (g.pick.read (k+1)) (k+1) y u
    if z[1024] then z else down go p g s k (shrink z g.cls (k+1))

@[specialize] def scan (t : @& Book) (go : Action) (u : Board) (w s : Nat) : List Group → Board
 | [] => u
 | g::gs =>
    let p := (Tight.read t.dues g.idx).paid
    if p.f < s then scan t go u w s gs else
    let k := min w (min g.max (allowed u g.cls))
    if k=0 || due p k < s then scan t go u w s gs else
    let z := down go p g s k (change u g.cls k true)
    if z[1024] then z else scan t go z w s gs

abbrev Walk := Nat → Board → Nat → Nat → Nat → Board
@[always_inline] def next (go : Walk) (base n l s : Nat) (v w p : Nat) (u : Board) : Board :=
 go v u n (l-5*w) (s+p-base)

@[specialize] def side (t : Book) (limit : Nat) (b : Bool) (go : Walk)
     (v : Nat) (u : Board) (n l s : Nat) : Board :=
 let cost := n + (if b then 2 else 1)
 if limit<cost || (b && s≤t.unit) then u else
 let e := l+(if b then 52 else 26)
 let base := if b then 2*t.unit else t.unit
 scan t (next go base cost e s) u (if e<30 then 5 else 6) (base+1-s)
    (Tight.read (choices b) v)

def good (t : Book) (total n l s : Nat) :=
 decide (s≤t.cap ∨ (n<l+10 ∧ s≤total))
def walk (t : Book) (limit total : Nat) : Nat → Walk
 | 0,_,u,n,l,s => if good t total n l s then u else u.set 1024 true
 | k+1,v,u,n,l,s =>
   if good t total n l s then
     let a := side t limit false (walk t limit total k) v u n l s
     if a[1024] then a else side t limit true (walk t limit total k) v a n l s
   else u.set 1024 true

def testBack (d : Code) (u : Board) (t : Book) :=
 let a := t.cap+d.c.score
 !(walk t (137-d.cost) a 137 (first d.label) u 0 0 a)[1024]
end Seven.ReverseArm
