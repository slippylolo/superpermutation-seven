import Tile
import DDelta
namespace Seven.Stride
open EndNames EndCost Tight Tile DTable
abbrev Action := Nat → Nat → Nat → Board → Board
def heavy (_defer : Unit := ()) := build 10080 (fun v => Tile.pack ((Front.geometry true).read v))
def choices (b : Bool) := if b then heavy else Tile.moves

@[specialize] def down (go : Action) (p : Six) (g : Group) (s : Nat) : Nat → Board → Board
 | 0,u => u
 | k+1,u =>
    let y := p.read (k+1)
    if y < s then change u g.cls (k+1) false else
    let z := go (g.pick.read (k+1)) (k+1) y u
    if z[1024] then z else down go p g s k (shrink z g.cls (k+1))

@[specialize] def scan (t : Book) (go : Action) (u : Board) (s : Nat) : List Group → Board
 | [] => u
 | g::gs =>
    let q := Tight.read t.dues g.idx
    if q.hi < s then scan t go u s gs else
    let k := min g.max (allowed u g.cls)
    if cash q.paid k < s then scan t go u s gs else
    let z := down go q.paid g s k (change u g.cls k true)
    if z[1024] then z else scan t go z s gs

abbrev Walk := Nat → Board → Int → Int → Nat → Nat → Board
def next (go : Walk) (balance D : Int) (n f : Nat) (v w a : Nat) (u : Board) : Board :=
 let y := D + 5*(w:Int)
 let r := f + (w==5).toNat
 if Front.good n r y then go v u (balance+a) y n r else u

@[specialize] def side (t : Book) (z : Plan d) (b : Bool) (go : Walk) (v : Nat) (u : Board)
     (s D : Int) (n f : Nat) : Board :=
 let a := s-DTable.charge t.unit b
 if a+t.cap ≤ z.minimum ∨ (b=true ∧ D≤26) then u else
 let balance := a-t.unit
 let least := (1+z.minimum-t.cap-balance).toNat
 scan t (next go balance (D-(if b then 52 else 26)) (n+bump b) f) u least
    (Tight.read (choices b) v)

def walk (t : Book) (z : Plan d) : Nat → Walk
 | 0,_,u,s,D,n,f => if validStop z n f s D then u else u.set 1024 true
 | k+1,v,u,s,D,n,f =>
   if validStop z n f s D then
     let a := side t z false (walk t z k) v u s D n f
     if a[1024] then a else side t z true (walk t z k) v a s D n f
   else u.set 1024 true

def testFront (d : Code) (u : Board) (t : Book) (z : Plan d) :=
 !(walk t z 137 (Front.finalNode d.label) u 0 (d.ceiling+d.offset) d.cost (count d.label))[1024]

end Seven.Stride
