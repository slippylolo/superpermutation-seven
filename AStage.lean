import Turbo

namespace Seven.AStage
open Tight Turbo

def base (i : Nat) : Rates :=
  load (Tight.read Tile.classes i) (Tight.read routes i) ⟨0,0,0,0,0,0⟩ 0
def scheme := Vector.ofFn (fun i : Fin 5040 => base i.val)
def costs (d : EndNames.Code) :=
  Vector.ofFn (fun i : Fin 1025 => Pace.small (d.c.p i.val))

@[always_inline] def write (g : @& Rates) (a b c d e f : UInt32) (w : Nat) : Rates :=
  let h := if w=6 then f else if w=4 then d else if w=3 then c else
           if w=2 then b else if w=1 then a else 0
  ⟨g.ta,g.tb,g.tc,g.td,g.te,g.tf,g.pick,a,b,c,d,e,f,h,min h e,min h d⟩

@[always_inline] def clip (y : UInt32) := min 1000000 y
@[always_inline] def tally (g : @& Rates) (p : @& Vector UInt32 1025) (u : @& Tile.Board) : Rates :=
  let a := p[g.cls.a.val]
  let b := clip (a + p[g.cls.b.val])
  let c := clip (b + p[g.cls.c.val])
  let d := clip (c + p[g.cls.d.val])
  let e := clip (d + p[g.cls.e.val])
  let f := clip (e + p[g.cls.f.val])
  write g a b c d e f (Tile.allowed u g.cls)

def direct (d : EndNames.Code) (u : Tile.Board) : Turbo.Book :=
  let p := costs d
  let rows := scheme.map (fun g => tally g p u)
  ⟨rows,Pace.small d.c.unit,Pace.small d.c.cap⟩

def generic (d : EndNames.Code) (a : Turbo.Book) (u : Tile.Board) :=
  decide (d.c.cap ≤ d.c.unit ∧ d.c.unit ≤ 100000) &&
   !(scan a (walk a 137) 0 (Board.ofFn (fun i=>u[i.val])) lead)[1024]
def check (d : EndNames.Code) :=
  let u := Tile.start d
  generic d (direct d u) u

end Seven.AStage
