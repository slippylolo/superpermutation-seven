import Tile
namespace Seven.Pace
open EndNames Tile Tight EndCost

@[always_inline] def small (n : Nat) := (min 1000000 n).toUInt32

structure Rates where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  hi : UInt32
@[always_inline] def Rates.get (p : Rates) (j : Nat) :=
  if j=6 then p.f else
  if j=5 then p.e else
  if j=4 then p.d else
  if j=3 then p.c else
  if j=2 then p.b else
  if j=1 then p.a else 0
def load (q : Six) (hi : Nat) : Rates :=
  ⟨small q.a,small q.b,small q.c,small q.d,small q.e,small q.f,small hi⟩

abbrev Go := Nat → Board → UInt32 → Board

@[specialize] def down (unit cap : UInt32) (go : Go) (p : @& Rates) (g : @& Tile.Group) (s : UInt32) : Nat → Board → Board
 | 0,u => u
 | k+1,u =>
    let y := s + p.get (k+1)
    if y ≤ unit then change u g.cls (k+1) false else
    if y-unit > cap then u.set 1024 true else
    let z := go (g.pick.read (k+1)) u (y-unit)
    if z[1024] then z else down unit cap go p g s k (shrink z g.cls (k+1))

@[specialize] def down1 (unit cap : UInt32) (go : Go) (p : @& Rates) (g : @& Group) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 1
    if y ≤ unit then change u g.cls 1 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (g.pick.read 1) u (y-unit)
    if z[1024] then z else (shrink z g.cls 1)

@[specialize] def down2 (unit cap : UInt32) (go : Go) (p : @& Rates) (g : @& Group) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 2
    if y ≤ unit then change u g.cls 2 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (g.pick.read 2) u (y-unit)
    if z[1024] then z else down1 unit cap go p g s (shrink z g.cls 2)

@[specialize] def down3 (unit cap : UInt32) (go : Go) (p : @& Rates) (g : @& Group) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 3
    if y ≤ unit then change u g.cls 3 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (g.pick.read 3) u (y-unit)
    if z[1024] then z else down2 unit cap go p g s (shrink z g.cls 3)

@[specialize] def down4 (unit cap : UInt32) (go : Go) (p : @& Rates) (g : @& Group) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 4
    if y ≤ unit then change u g.cls 4 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (g.pick.read 4) u (y-unit)
    if z[1024] then z else down3 unit cap go p g s (shrink z g.cls 4)

@[specialize] def down5 (unit cap : UInt32) (go : Go) (p : @& Rates) (g : @& Group) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 5
    if y ≤ unit then change u g.cls 5 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (g.pick.read 5) u (y-unit)
    if z[1024] then z else down4 unit cap go p g s (shrink z g.cls 5)

@[specialize] def down6 (unit cap : UInt32) (go : Go) (p : @& Rates) (g : @& Group) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 6
    if y ≤ unit then change u g.cls 6 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (g.pick.read 6) u (y-unit)
    if z[1024] then z else down5 unit cap go p g s (shrink z g.cls 6)

@[specialize] def wide (unit cap : UInt32) (go : Go) (p : @& Rates) (g : @& Group) (s : UInt32) (k : Nat) (u : Board) : Board :=
  if k=6 then down6 unit cap go p g s u else
  if k=5 then down5 unit cap go p g s u else
  if k=4 then down4 unit cap go p g s u else
  if k=3 then down3 unit cap go p g s u else
  if k=2 then down2 unit cap go p g s u else
  if k=1 then down1 unit cap go p g s u else
  u

structure Book where
  dues : Memo Rates
  unit : UInt32
  cap : UInt32

@[specialize] def scan (t : @& Book) (go : Go) (u : Board) (s : UInt32) : (xs : @& List Tile.Group) → Board
 | [] => u
 | g::gs =>
    if h : g.idx < t.dues.data.size then
    let q := t.dues.data[g.idx]
    if s+q.hi ≤ t.unit then scan t go u s gs else
    let k := min g.max (allowed u g.cls)
    if s+q.get k ≤ t.unit then scan t go u s gs else
    let z := wide t.unit t.cap go q g s k (change u g.cls k true)
    if z[1024] then z else scan t go z s gs
    else u.set 1024 true

def walk (t : @& Book) : Nat → Go
  | 0 => fun _ u _ => u
  | n+1 => fun v u s => if h : v<Tile.moves.data.size then scan t (walk t n) u s Tile.moves.data[v] else u.set 1024 true


def convert (q : Tile.Rates) : Rates := load q.paid q.hi
def stage (t : Tile.Book) : Book :=
  ⟨⟨t.dues.data.map convert, fun i => convert (t.dues.other i)⟩,small t.unit,small t.cap⟩
def run (t : Tile.Book) (u : Tile.Board) :=
  let a := stage t
  decide (t.cap ≤ t.unit ∧ t.unit ≤ 100000) &&
   !(scan a (walk a 137) u 0 Tile.starts)[1024]
def check (d : Code) :=
  let u := Tile.start d
  let t : Tile.Book := ⟨Tile.prices d u,d.c.unit,d.c.cap⟩
  run t u
end Seven.Pace
