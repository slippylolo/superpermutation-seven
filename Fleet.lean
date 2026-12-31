import Stride
import Turbo
namespace Seven.Fleet
open EndNames EndCost Tight DTable
abbrev Group := Tile.Group
abbrev Board := Turbo.Board
abbrev Action := Nat → Nat → Nat → Board → Board
@[always_inline] def cash (p : @& Turbo.Rates) (k : Nat) : Nat := (p.get k).toNat
@[specialize] def down1 (go : Action) (p : @& Turbo.Rates) (g : @& Group) (s : Nat) (u : Board) : Board :=
    let y := cash p 1
    if y < s then Turbo.change u g.cls 1 false else
    let z := go (g.pick.read 1) 1 y u
    if z[1024] then z else Turbo.shrink z g.cls 1
@[specialize] def down2 (go : Action) (p : @& Turbo.Rates) (g : @& Group) (s : Nat) (u : Board) : Board :=
    let y := cash p 2
    if y < s then Turbo.change u g.cls 2 false else
    let z := go (g.pick.read 2) 2 y u
    if z[1024] then z else down1 go p g s (Turbo.shrink z g.cls 2)
@[specialize] def down3 (go : Action) (p : @& Turbo.Rates) (g : @& Group) (s : Nat) (u : Board) : Board :=
    let y := cash p 3
    if y < s then Turbo.change u g.cls 3 false else
    let z := go (g.pick.read 3) 3 y u
    if z[1024] then z else down2 go p g s (Turbo.shrink z g.cls 3)
@[specialize] def down4 (go : Action) (p : @& Turbo.Rates) (g : @& Group) (s : Nat) (u : Board) : Board :=
    let y := cash p 4
    if y < s then Turbo.change u g.cls 4 false else
    let z := go (g.pick.read 4) 4 y u
    if z[1024] then z else down3 go p g s (Turbo.shrink z g.cls 4)
@[specialize] def down5 (go : Action) (p : @& Turbo.Rates) (g : @& Group) (s : Nat) (u : Board) : Board :=
    let y := cash p 5
    if y < s then Turbo.change u g.cls 5 false else
    let z := go (g.pick.read 5) 5 y u
    if z[1024] then z else down4 go p g s (Turbo.shrink z g.cls 5)
@[specialize] def down6 (go : Action) (p : @& Turbo.Rates) (g : @& Group) (s : Nat) (u : Board) : Board :=
    let y := cash p 6
    if y < s then Turbo.change u g.cls 6 false else
    let z := go (g.pick.read 6) 6 y u
    if z[1024] then z else down5 go p g s (Turbo.shrink z g.cls 6)
@[specialize] def down (go : Action) (p : @& Turbo.Rates) (g : @& Group) (s k : Nat) (u : Board) : Board :=
  if k=6 then down6 go p g s u else
  if k=5 then down5 go p g s u else
  if k=4 then down4 go p g s u else
  if k=3 then down3 go p g s u else
  if k=2 then down2 go p g s u else
  if k=1 then down1 go p g s u else
  u
structure Book where
  table : Turbo.Book
  unit : Nat
  cap : Nat
def stage (t : Tile.Book) : Book := ⟨Turbo.stage t,t.unit,t.cap⟩
@[specialize] def scan (t : @& Book) (go : Action) (u : Board) (s : Nat) : (gs : @& List Group) → Board
 | [] => u
 | g::gs =>
    if h : g.idx<5040 then
      let p := t.table.dues[g.idx]
      if p.f.toNat≥1000000 then u.set 1024 true else
      if p.hi.toNat < s then scan t go u s gs else
      let k := min g.max (Turbo.allowed u g.cls)
      if cash p k < s then scan t go u s gs else
      let z := down go p g s k (Turbo.change u g.cls k true)
      if z[1024] then z else scan t go z s gs
    else u.set 1024 true
abbrev Walk := Nat → Board → Int → Int → Nat → Nat → Board
@[always_inline] def next (go : Walk) (balance D : Int) (n f : Nat) (v w a : Nat) (u : Board) : Board :=
 let y := D + 5*(w:Int)
 let r := f + (w==5).toNat
 if Front.good n r y then go v u (balance+a) y n r else u

@[specialize] def side (t : @& Book) (z : Plan d) (b : Bool) (go : Walk) (v : Nat) (u : Board)
     (s D : Int) (n f : Nat) : Board :=
 let a := s-DTable.charge t.unit b
 if a+t.cap ≤ z.minimum ∨ (b=true ∧ D≤26) then u else
 let balance := a-t.unit
 let least := (1+z.minimum-t.cap-balance).toNat
 scan t (next go balance (D-(if b then 52 else 26)) (n+bump b) f) u least
    (Tight.read (Stride.choices b) v)

def walk (t : @& Book) (z : Plan d) : Nat → Walk
 | 0,_,u,s,D,n,f => if validStop z n f s D then u else u.set 1024 true
 | k+1,v,u,s,D,n,f =>
   if validStop z n f s D then
     let a := side t z false (walk t z k) v u s D n f
     if a[1024] then a else side t z true (walk t z k) v a s D n f
   else u.set 1024 true

def testFront (d : Code) (u : Board) (t : @& Book) (z : Plan d) :=
 !(walk t z 137 (Front.finalNode d.label) u 0 (d.ceiling+d.offset) d.cost (count d.label))[1024]

end Seven.Fleet
