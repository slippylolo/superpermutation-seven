import TurboBoard
namespace Seven.Turbo
open EndNames Tile Tight EndCost

abbrev Address := { i : USize // i.toNat < 5040 }
def address (g : Tile.Group) : Address :=
 if h : g.idx < 5040 then ⟨USize.ofNat32 g.idx (by omega),h⟩ else ⟨0,by decide⟩
inductive Nav where
 | bad
 | nil
 | head (i : Address) (rest : Nav)
 | use0 (a b d : Tag16) (x0 x1 x2 x3 x4 : Address)
 | use1 (x0 x1 : Address)
def fits (g : Tile.Group) (k : Nat) := g.idx < 5040 ∧ g.max = k
instance (g : Tile.Group) (k : Nat) : Decidable (fits g k) := inferInstanceAs (Decidable (g.idx < 5040 ∧ g.max = k))

def nav : List Tile.Group → Nav
 | [a,b,c,d,e] =>
    if fits a 4 ∧ fits b 5 ∧ fits c 6 ∧ fits d 6 ∧ fits e 4 then
      .use0 (bake a.cls.a) (bake b.cls.a) (bake d.cls.e) (address a) (address b) (address c) (address d) (address e)
    else .bad
 | [a,b] =>
    if fits a 6 ∧ fits b 4 then .use1 (address a) (address b) else .bad
 | _ => .bad

def steps := Tile.moves.data.map nav
def first : List Tile.Group → Nav
 | [] => .nil
 | g::gs => if fits g 6 then .head (address g) (first gs) else .bad
def lead := first Tile.starts

def route (i : Nat) := if h : i<steps.size then steps[i] else .bad
structure Exits where
  a : Nav
  b : Nav
  c : Nav
  d : Nav
  e : Nav
  f : Nav
def exits (q : Six) : Exits := ⟨route q.a,route q.b,route q.c,route q.d,route q.e,route q.f⟩
def routes := build 5040 (fun i => exits (Tight.read Tile.ends i))
structure Rates where
  ta : Tag16
  tb : Tag16
  tc : Tag16
  td : Tag16
  te : Tag16
  tf : Tag16
  pick : Exits
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  hi : UInt32
  hi5 : UInt32
  hi4 : UInt32
@[always_inline] def Rates.cls (q : @& Rates) : Tags := ⟨q.ta.index,q.tb.index,q.tc.index,q.td.index,q.te.index,q.tf.index⟩
@[always_inline] def Rates.get (p : Rates) (j : Nat) :=
  if j=6 then p.f else
  if j=5 then p.e else
  if j=4 then p.d else
  if j=3 then p.c else
  if j=2 then p.b else
  if j=1 then p.a else 0
@[always_inline] abbrev small := Pace.small
def load (c : Tags) (a : Exits) (q : Six) (hi : Nat) : Rates :=
  ⟨bake c.a,bake c.b,bake c.c,bake c.d,bake c.e,bake c.f,a,small q.a,small q.b,small q.c,small q.d,small q.e,small q.f,small (min hi q.f),small (min hi q.e),small (min hi q.d)⟩

abbrev Go := Nav → Board → UInt32 → Board

@[specialize] def down1 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 1
    if y ≤ unit then change u p.cls 1 false else
    if y-unit > cap then u.set 1024 true else
    let z := go p.pick.a u (y-unit)
    if z[1024] then z else (shrink z p.cls 1)

@[specialize] def down2 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 2
    if y ≤ unit then change u p.cls 2 false else
    if y-unit > cap then u.set 1024 true else
    let z := go p.pick.b u (y-unit)
    if z[1024] then z else down1 unit cap go p s (shrink z p.cls 2)

@[specialize] def down3 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 3
    if y ≤ unit then change u p.cls 3 false else
    if y-unit > cap then u.set 1024 true else
    let z := go p.pick.c u (y-unit)
    if z[1024] then z else down2 unit cap go p s (shrink z p.cls 3)

@[specialize] def down4 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 4
    if y ≤ unit then change u p.cls 4 false else
    if y-unit > cap then u.set 1024 true else
    let z := go p.pick.d u (y-unit)
    if z[1024] then z else down3 unit cap go p s (shrink z p.cls 4)

@[specialize] def down5 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 5
    if y ≤ unit then change u p.cls 5 false else
    if y-unit > cap then u.set 1024 true else
    let z := go p.pick.e u (y-unit)
    if z[1024] then z else down4 unit cap go p s (shrink z p.cls 5)

@[specialize] def down6 (unit cap : UInt32) (go : Go) (p : @& Rates) (s : UInt32) (u : Board) : Board :=
    let y := s + p.get 6
    if y ≤ unit then change u p.cls 6 false else
    if y-unit > cap then u.set 1024 true else
    let z := go p.pick.f u (y-unit)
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
  dues : Vector Rates 5040
  unit : UInt32
  cap : UInt32


@[always_inline] def probe4 (t : @& Book) (go : Go) (s : UInt32) (u : Board) (v : Address) : Board :=
    let q := t.dues.uget v.val v.property
    if s+q.hi4 ≤ t.unit then u else
    if u[q.cls.a.val] then u else
    if u[q.cls.b.val] then
      if s+q.get 1 ≤ t.unit then u else
      down1 t.unit t.cap go q s (change u q.cls 1 true)
    else
    if u[q.cls.c.val] then
      if s+q.get 2 ≤ t.unit then u else
      down2 t.unit t.cap go q s (change u q.cls 2 true)
    else
    if u[q.cls.d.val] then
      if s+q.get 3 ≤ t.unit then u else
      down3 t.unit t.cap go q s (change u q.cls 3 true)
    else
    down4 t.unit t.cap go q s (change u q.cls 4 true)

@[always_inline] def probe5 (t : @& Book) (go : Go) (s : UInt32) (u : Board) (v : Address) : Board :=
    let q := t.dues.uget v.val v.property
    if s+q.hi5 ≤ t.unit then u else
    if u[q.cls.a.val] then u else
    if u[q.cls.b.val] then
      if s+q.get 1 ≤ t.unit then u else
      down1 t.unit t.cap go q s (change u q.cls 1 true)
    else
    if u[q.cls.c.val] then
      if s+q.get 2 ≤ t.unit then u else
      down2 t.unit t.cap go q s (change u q.cls 2 true)
    else
    if u[q.cls.d.val] then
      if s+q.get 3 ≤ t.unit then u else
      down3 t.unit t.cap go q s (change u q.cls 3 true)
    else
    if (u[q.cls.e.val] || u[q.cls.f.val]) then
      if s+q.get 4 ≤ t.unit then u else
      down4 t.unit t.cap go q s (change u q.cls 4 true)
    else
    down5 t.unit t.cap go q s (change u q.cls 5 true)

@[always_inline] def probe6 (t : @& Book) (go : Go) (s : UInt32) (u : Board) (v : Address) : Board :=
    let q := t.dues.uget v.val v.property
    if s+q.hi ≤ t.unit then u else
    if u[q.cls.a.val] then u else
    if u[q.cls.b.val] then
      if s+q.get 1 ≤ t.unit then u else
      down1 t.unit t.cap go q s (change u q.cls 1 true)
    else
    if u[q.cls.c.val] then
      if s+q.get 2 ≤ t.unit then u else
      down2 t.unit t.cap go q s (change u q.cls 2 true)
    else
    if u[q.cls.d.val] then
      if s+q.get 3 ≤ t.unit then u else
      down3 t.unit t.cap go q s (change u q.cls 3 true)
    else
    if (u[q.cls.e.val] || u[q.cls.f.val]) then
      if s+q.get 4 ≤ t.unit then u else
      down4 t.unit t.cap go q s (change u q.cls 4 true)
    else
    down6 t.unit t.cap go q s (change u q.cls 6 true)

@[specialize] def scan (t : @& Book) (go : Go) (s : UInt32) (u : Board) : (xs : @& Nav) → Board
 | .bad => u.set 1024 true
 | .nil => u
 | .head i gs =>
    let u := probe6 t go s u i
    if u[1024] then u else scan t go s u gs
 | .use0 a b d x0 x1 x2 x3 x4 =>
    if u[a.index.val] && u[b.index.val] then
      let u := probe6 t go s u x2
      if u[1024] then u else
      let u := if u[d.index.val] then probe4 t go s u x3 else probe6 t go s u x3
      if u[1024] then u else
      probe4 t go s u x4
    else
    let u := probe4 t go s u x0
    if u[1024] then u else
    let u := probe5 t go s u x1
    if u[1024] then u else
    let u := probe6 t go s u x2
    if u[1024] then u else
    let u := probe6 t go s u x3
    if u[1024] then u else
    probe4 t go s u x4
 | .use1 x0 x1 =>
    let u := probe6 t go s u x0
    if u[1024] then u else
    probe4 t go s u x1

def walk (t : @& Book) : Nat → Go
  | 0 => fun _ u _ => u
  | n+1 => fun v u s => scan t (walk t n) s u v

def convert (v : Nat) (q : Tile.Rates) : Rates :=
  load (Tight.read classes v) (Tight.read routes v) q.paid q.hi
def stage (t : Tile.Book) : Book :=
  ⟨Vector.ofFn (fun i => convert i.val (Tight.read t.dues i.val)),small t.unit,small t.cap⟩
def run (t : Tile.Book) (u : Tile.Board) :=
  let a := stage t
  decide (t.cap ≤ t.unit ∧ t.unit ≤ 100000) &&
   !(scan a (walk a 137) 0 (Board.ofFn (fun i=>u[i.val])) lead)[1024]
def check (d : Code) :=
  let u := Tile.start d
  let t : Tile.Book := ⟨Tile.prices d u,d.c.unit,d.c.cap⟩
  run t u
end Seven.Turbo
