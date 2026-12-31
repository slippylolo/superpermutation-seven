import Tight
namespace Seven.Tile
open EndNames EndCost Tight
abbrev Id := Fin 1025
abbrev Board := Vector Bool 1025

def tag (n : Nat) : Id := if h : n < 1025 then ⟨n,h⟩ else 1024
structure Tags where
 a : Id
 b : Id
 c : Id
 d : Id
 e : Id
 f : Id

def tags (t : Six) : Tags := ⟨tag t.a,tag t.b,tag t.c,tag t.d,tag t.e,tag t.f⟩
@[always_inline] def allowed (u : Board) (c : Tags) :=
  if u[c.a.val] then 0 else if u[c.b.val] then 1 else
  if u[c.c.val] then 2 else if u[c.d.val] then 3 else
  if u[c.e.val] || u[c.f.val] then 4 else 6

@[always_inline] def change (u : Board) (c : Tags) (k : Nat) (v : Bool) : Board :=
  if k=0 then u else
  let u := u.set c.a.val v
  if k=1 then u else
  let u := u.set c.b.val v
  if k=2 then u else
  let u := u.set c.c.val v
  if k=3 then u else
  let u := u.set c.d.val v
  if k=4 then u else (u.set c.e.val v).set c.f.val v

@[always_inline] def shrink (u : Board) (c : Tags) (k : Nat) : Board :=
  if k=6 then u else
  if k=5 then (u.set c.e.val false).set c.f.val false else
  if k=4 then u.set c.d.val false else
  if k=3 then u.set c.c.val false else
  if k=2 then u.set c.b.val false else
  u.set c.a.val false

def classes := build 5040 (fun v => tags (Tight.read vectors v))
def exits (v : Nat) : Six :=
  let f (k : Nat) := (arcs.read (6*v+k)).next
  ⟨f 0,f 1,f 2,f 3,f 4,f 5⟩
def ends := build 5040 exits

structure Group where
  idx : Nat
  max : Nat
  cls : Tags
  pick : Six

def group (v w : Nat) : Group := ⟨v,w,Tight.read classes v,Tight.read ends v⟩

def pack (xs : List Nat) :=
  ((xs.map (· / 6)).eraseDups).map fun v =>
    group v (xs.foldl (fun a z => if z/6 == v then max a (z%6+1) else a) 0)

def starts := (List.range 5040).map fun v => group v 6
def moves := build 10080 (fun n => Tile.pack (Front.light.read n))

@[always_inline] def cash (p : Six) (k : Nat) := if k=0 then 0 else p.read k
abbrev Go := Nat → Board → Nat → Board

@[specialize] def down (unit cap : Nat) (go : Go) (p : Six) (g : Group) (s : Nat) : Nat → Board → Board
 | 0,u => u
 | k+1,u =>
    let y := s + p.read (k+1)
    if y ≤ unit then change u g.cls (k+1) false else
    if y-unit > cap then u.set 1024 true else
    let z := go (g.pick.read (k+1)) u (y-unit)
    if z[1024] then z else down unit cap go p g s k (shrink z g.cls (k+1))

structure Rates where
  paid : Six
  hi : Nat
structure Book where
  dues : Memo Rates
  unit : Nat
  cap : Nat

@[specialize] def scan (t : Book) (go : Go) (u : Board) (s : Nat) : List Group → Board
 | [] => u
 | g::gs =>
    let q := Tight.read t.dues g.idx
    if s+q.hi ≤ t.unit then scan t go u s gs else
    let k := min g.max (allowed u g.cls)
    if s+cash q.paid k ≤ t.unit then scan t go u s gs else
    let z := down t.unit t.cap go q.paid g s k (change u g.cls k true)
    if z[1024] then z else scan t go z s gs

def walk (t : Book) : Nat → Go
  | 0 => fun _ u _ => u
  | n+1 => fun v u s => scan t (walk t n) u s (Tight.read moves v)

def prices (d : Code) (u : Board) :=
 let cashes := Tight.dues d
 build 5040 fun v =>
    let p := Tight.read cashes v
    Rates.mk p (cash p (allowed u (Tight.read classes v)))
def start (d : Code) : Board :=
 let m := Tight.fixed d.label
 Vector.ofFn (fun (i : Id) => i.val<1024 && m.testBit i)
def check (d : Code) :=
  let u := start d
  let t : Book := ⟨prices d u,d.c.unit,d.c.cap⟩
  decide (d.c.cap ≤ d.c.unit) && !(scan t (walk t 137) u 0 Tile.starts)[1024]
end Seven.Tile
