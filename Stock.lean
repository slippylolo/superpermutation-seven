import AStage
namespace Seven.Stock
open AStage Turbo

@[always_inline] def tally (g : @& Rates) (p : @& Vector UInt32 1025) (u : @& Turbo.Board) : Rates :=
  let a := p[g.cls.a.val]
  let b := clip (a + p[g.cls.b.val])
  let c := clip (b + p[g.cls.c.val])
  let d := clip (c + p[g.cls.d.val])
  let e := clip (d + p[g.cls.e.val])
  let f := clip (e + p[g.cls.f.val])
  write g a b c d e f (Turbo.allowed u g.cls)

def direct (d : EndNames.Code) (u : Turbo.Board) : Turbo.Book :=
  let p := costs d
  let rows := scheme.map (fun g => tally g p u)
  ⟨rows,Pace.small d.c.unit,Pace.small d.c.cap⟩

end Seven.Stock
