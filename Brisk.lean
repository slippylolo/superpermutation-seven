import Pace
namespace Seven.Brisk
open EndNames Tile Tight EndCost

structure Rates where
  ta : Id
  tb : Id
  tc : Id
  td : Id
  te : Id
  tf : Id
  va : Nat
  vb : Nat
  vc : Nat
  vd : Nat
  ve : Nat
  vf : Nat
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  hi : UInt32
@[always_inline] def Rates.cls (q : @& Rates) : Tags := ⟨q.ta,q.tb,q.tc,q.td,q.te,q.tf⟩
@[always_inline] def Rates.pick (q : @& Rates) : Six := ⟨q.va,q.vb,q.vc,q.vd,q.ve,q.vf⟩
@[always_inline] def Rates.get (p : Rates) (j : Nat) :=
  if j=6 then p.f else
  if j=5 then p.e else
  if j=4 then p.d else
  if j=3 then p.c else
  if j=2 then p.b else
  if j=1 then p.a else 0
@[always_inline] def small (n : Nat) := (min 1000000 n).toUInt32
def load (c : Tags) (a : Six) (q : Six) (hi : Nat) : Rates :=
  ⟨c.a,c.b,c.c,c.d,c.e,c.f,a.a,a.b,a.c,a.d,a.e,a.f,small q.a,small q.b,small q.c,small q.d,small q.e,small q.f,small hi⟩

abbrev Go := Nat → Board → UInt32 → Board

@[specialize] def down1 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 1
    if y ≤ unit then change u p.cls 1 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (p.pick.read 1) u (y-unit)
    if z[1024] then z else (shrink z p.cls 1)

@[specialize] def down2 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 2
    if y ≤ unit then change u p.cls 2 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (p.pick.read 2) u (y-unit)
    if z[1024] then z else down1 unit cap go p s (shrink z p.cls 2)

@[specialize] def down3 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 3
    if y ≤ unit then change u p.cls 3 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (p.pick.read 3) u (y-unit)
    if z[1024] then z else down2 unit cap go p s (shrink z p.cls 3)

@[specialize] def down4 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 4
    if y ≤ unit then change u p.cls 4 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (p.pick.read 4) u (y-unit)
    if z[1024] then z else down3 unit cap go p s (shrink z p.cls 4)

@[specialize] def down5 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 5
    if y ≤ unit then change u p.cls 5 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (p.pick.read 5) u (y-unit)
    if z[1024] then z else down4 unit cap go p s (shrink z p.cls 5)

@[specialize] def down6 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 6
    if y ≤ unit then change u p.cls 6 false else
    if y-unit > cap then u.set 1024 true else
    let z := go (p.pick.read 6) u (y-unit)
    if z[1024] then z else down5 unit cap go p s (shrink z p.cls 6)

@[specialize] def down (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (k : Nat) (u : Board) : Board :=
  if k=6 then down6 unit cap go p s u else
  if k=5 then down5 unit cap go p s u else
  if k=4 then down4 unit cap go p s u else
  if k=3 then down3 unit cap go p s u else
  if k=2 then down2 unit cap go p s u else
  if k=1 then down1 unit cap go p s u else
  u

structure Book where
  dues : Memo Rates
  unit : UInt32
  cap : UInt32

inductive Nav where
 | stop
 | step (idx k : Nat) (rest : Nav)
def nav : List Tile.Group → Nav
 | [] => .stop
 | g::gs => .step g.idx g.max (nav gs)
def steps := Tile.moves.data.map nav
def lead := nav Tile.starts

@[specialize] def scan (t : @& Book) (go : Go) (s : UInt32) (u : Board) : (xs : @& Nav) → Board
  | .stop => u
  | .step idx w gs =>
    if h : idx < t.dues.data.size then
    let q := t.dues.data[idx]
    if s+q.hi ≤ t.unit then scan t go s u gs else
    let k := min w (allowed u q.cls)
    if s+q.get k ≤ t.unit then scan t go s u gs else
    let z := down t.unit t.cap go q s k (change u q.cls k true)
    if z[1024] then z else scan t go s z gs
    else u.set 1024 true

def walk (t : @& Book) : Nat → Go
  | 0 => fun _ u _ => u
  | n+1 => fun v u s =>
     if h : v<steps.size then
       scan t (walk t n) s u steps[v]
     else u.set 1024 true

def convert (v : Nat) (q : Tile.Rates) : Rates :=
  load (Tight.read classes v) (Tight.read ends v) q.paid q.hi
def stage (t : Tile.Book) : Book :=
  ⟨build t.dues.data.size (fun v => convert v (Tight.read t.dues v)),small t.unit,small t.cap⟩
def run (t : Tile.Book) (u : Tile.Board) :=
  let a := stage t
  decide (t.cap ≤ t.unit ∧ t.unit ≤ 100000) &&
   !(scan a (walk a 137) 0 u lead)[1024]
def check (d : Code) :=
  let u := Tile.start d
  let t : Tile.Book := ⟨Tile.prices d u,d.c.unit,d.c.cap⟩
  run t u
end Seven.Brisk
