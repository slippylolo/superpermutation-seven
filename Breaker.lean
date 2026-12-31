import Fleet
namespace Seven.Breaker
open Turbo
structure Item where
  idx : Address
  w : Nat
  pick : Tight.Six
  a : Tag16
  b : Tag16
  c : Tag16
  d : Tag16
  e : Tag16
  f : Tag16

@[always_inline] def Item.cls (p : @& Item) : Tile.Tags :=
 ⟨p.a.index,p.b.index,p.c.index,p.d.index,p.e.index,p.f.index⟩
@[always_inline] def Item.group (p : @& Item) : Tile.Group :=
 ⟨p.idx.val.toNat,p.w,p.cls,p.pick⟩

def item (g : Tile.Group) : Item :=
 ⟨address g,g.max,g.pick,bake g.cls.a,bake g.cls.b,bake g.cls.c,
   bake g.cls.d,bake g.cls.e,bake g.cls.f⟩

inductive Nav where
 | done
 | fail
 | more (p : Item) (rest : Nav)

def layout : List Tile.Group → Nav
 | [] => .done
 | g::gs => if g.idx < 5040 then .more (item g) (layout gs) else .fail
def scale (b : Bool) := EndCost.build 10080 fun v=> layout (Tight.read (Stride.choices b) v)
def heavy := scale true
def light := scale false
def choices (b : Bool) := if b then heavy else light

@[always_inline] def span (q : @& Item) (u : @& Board) :=
 if u[q.a.index.val] || q.w=0 then 0 else
 if u[q.b.index.val] || q.w=1 then 1 else
 if u[q.c.index.val] || q.w=2 then 2 else
 if u[q.d.index.val] || q.w=3 then 3 else
 if q.w=4 || u[q.e.index.val] || u[q.f.index.val] then 4 else
 if q.w=5 then 5 else 6

@[specialize] def down1 (go : Fleet.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Fleet.cash p 1
    if y < s then Turbo.change u g.cls 1 false else
    let z := go (g.pick.read 1) 1 y u
    if z[1024] then z else Turbo.shrink z g.cls 1
@[specialize] def down2 (go : Fleet.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Fleet.cash p 2
    if y < s then Turbo.change u g.cls 2 false else
    let z := go (g.pick.read 2) 2 y u
    if z[1024] then z else down1 go p g s (Turbo.shrink z g.cls 2)
@[specialize] def down3 (go : Fleet.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Fleet.cash p 3
    if y < s then Turbo.change u g.cls 3 false else
    let z := go (g.pick.read 3) 3 y u
    if z[1024] then z else down2 go p g s (Turbo.shrink z g.cls 3)
@[specialize] def down4 (go : Fleet.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Fleet.cash p 4
    if y < s then Turbo.change u g.cls 4 false else
    let z := go (g.pick.read 4) 4 y u
    if z[1024] then z else down3 go p g s (Turbo.shrink z g.cls 4)
@[specialize] def down5 (go : Fleet.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Fleet.cash p 5
    if y < s then Turbo.change u g.cls 5 false else
    let z := go (g.pick.read 5) 5 y u
    if z[1024] then z else down4 go p g s (Turbo.shrink z g.cls 5)
@[specialize] def down6 (go : Fleet.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Fleet.cash p 6
    if y < s then Turbo.change u g.cls 6 false else
    let z := go (g.pick.read 6) 6 y u
    if z[1024] then z else down5 go p g s (Turbo.shrink z g.cls 6)
@[specialize] def down (go : Fleet.Action) (p : @& Turbo.Rates) (g : @& Item) (s k : Nat) (u : Board) : Board :=
  if k=6 then down6 go p g s u else
  if k=5 then down5 go p g s u else
  if k=4 then down4 go p g s u else
  if k=3 then down3 go p g s u else
  if k=2 then down2 go p g s u else
  if k=1 then down1 go p g s u else
  u
@[specialize] def scan (t : @& Fleet.Book) (go : Fleet.Action) (u : Board) (s : Nat) : (xs : @& Nav) → Board
 | .done => u
 | .fail => u.set 1024 true
 | .more g gs =>
   let p := t.table.dues.uget g.idx.val g.idx.property
   if p.f.toNat≥1000000 then u.set 1024 true else
   if p.hi.toNat<s then scan t go u s gs else
   let k := span g u
   if Fleet.cash p k<s then scan t go u s gs else
   let a := down go p g s k (change u g.cls k true)
   if a[1024] then a else scan t go a s gs

@[always_inline] def go (t : @& Fleet.Book) (f : Fleet.Action) (u : Board) (s : Nat) (b : Bool) (v : Nat) :=
 scan t f u s (Tight.read (choices b) v)
end Seven.Breaker
