import ReverseArm
import Turbo
namespace Seven.Recoil
open EndNames EndCost Tight DTable
abbrev Group := Tile.Group
abbrev Board := Turbo.Board
abbrev Action := Nat → Nat → Nat → Board → Board
@[always_inline] def cash (p : @& Turbo.Rates) (k : Nat) : Nat := if k=6 then p.f.toNat else p.f.toNat-(p.get (6-k)).toNat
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
@[specialize] def scan (t : @& Book) (go : Action) (u : Board) (w s : Nat) : (gs : @& List Group) → Board
 | [] => u
 | g::gs =>
    if h : g.idx<5040 then
      let p := t.table.dues[g.idx]
      if p.f.toNat≥1000000 then u.set 1024 true else
      if p.f.toNat < s then scan t go u w s gs else
      let k := min w (min g.max (Turbo.allowed u g.cls))
      if k=0 || cash p k < s then scan t go u w s gs else
      let z := down go p g s k (Turbo.change u g.cls k true)
      if z[1024] then z else scan t go z w s gs
    else u.set 1024 true
abbrev Walk := Nat → Board → Nat → Nat → Nat → Board
@[always_inline] def next (go : Walk) (base n l s : Nat) (v w p : Nat) (u : Board) : Board :=
 go v u n (l-5*w) (s+p-base)

@[specialize] def side (t : @& Book) (limit : Nat) (b : Bool) (go : Walk)
     (v : Nat) (u : Board) (n l s : Nat) : Board :=
 let cost := n + (if b then 2 else 1)
 if limit<cost || (b && s≤t.unit) then u else
 let e := l+(if b then 52 else 26)
 let base := if b then 2*t.unit else t.unit
 scan t (next go base cost e s) u (if e<30 then 5 else 6) (base+1-s)
    (Tight.read (ReverseArm.choices b) v)

def good (t : @& Book) (total n l s : Nat) :=
 decide (s≤t.cap ∨ (n<l+10 ∧ s≤total))
def walk (t : @& Book) (limit total : Nat) : Nat → Walk
 | 0,_,u,n,l,s => if good t total n l s then u else u.set 1024 true
 | k+1,v,u,n,l,s =>
   if good t total n l s then
     let a := side t limit false (walk t limit total k) v u n l s
     if a[1024] then a else side t limit true (walk t limit total k) v a n l s
   else u.set 1024 true

def testBack (d : Code) (u : Board) (t : @& Book) :=
 let a := t.cap+d.c.score
 !(walk t (137-d.cost) a 137 (first d.label) u 0 0 a)[1024]
end Seven.Recoil
