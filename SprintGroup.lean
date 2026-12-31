import SevenPlus.LeadSearch
import SlabCross
namespace Seven.PositiveBridge.SprintCross
abbrev Act := Nat × Bool
abbrev Label := Nat → Nat
abbrev Get := Fast.Row → Fast.Info
abbrev Found := Lead.Mark → Nat → Bool

structure Saved where
  table : Array Nat
  raw : Label

def save (f : Label) : Saved := ⟨Array.ofFn (fun i : Fin 5040 => f i),f⟩
def Saved.read (d : Saved) (i : Nat) := if h : i < d.table.size then d.table[i] else d.raw i

structure Cells where
  grid : Array (Array Fast.Info)
  raw : Nat → Nat → Fast.Info

def saveGet (f : Get) : Cells :=
  let raw := fun i k => f (i,k)
  ⟨Sole.grid 7 raw,raw⟩

def Cells.read (d : Cells) (v : Fast.Row) := Sole.read d.grid d.raw v.1 v.2

def rote (pi : Label) (flip : Bool) (rev : Label) (get : Get) (xs : Lead.Path) :=
  let ys := xs.map fun r => (pi r.1,r.2)
  if flip then ys.reverse.map (fun r => (rev (get r).last,r.2)) else ys

def found (f : Found) (rev : Label) (get : Get) (xs : Lead.Path) :=
  let z := xs.foldl (fun a r => Lead.add a r (get r)) (⟨0,0,0,0⟩ : Lead.Mark)
  f z (rev (xs.headD (0,0)).1)

structure Frame where
  table : List (Saved × Bool)
  rev : Saved
  grid : Cells

@[noinline] def prepare (acts : List Act) (relab : Nat → Label) (rev : Label) (get : Get) : Frame :=
  ⟨acts.map fun a => (save (relab a.1),a.2),save rev,saveGet get⟩

@[noinline] def labels (frm : Frame) (f : Found) (xs : Lead.Path) :=
  frm.table.any fun a => found f frm.rev.read frm.grid.read
    (rote a.1.read a.2 frm.rev.read frm.grid.read xs)
end Seven.PositiveBridge.SprintCross
