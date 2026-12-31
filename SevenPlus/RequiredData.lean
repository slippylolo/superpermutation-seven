import SevenPlus.OpenMotifs
import SevenPlus.Indexed
import SevenPlus.RenameWord
import SevenPlus.Effective
namespace Seven.Required

structure Shape where
  pieces : Nat
  rows : Nat
  score : Nat
  mask : Nat
deriving DecidableEq, Repr, BEq, Hashable, Inhabited

abbrev Pattern := List Micro.Token

def expand (pat : Pattern) := pat.flatMap fun t => ShortHoles.row (t.2-1) t.1

def maskOf : List ShortHoles.Word → Nat
  | [] => 0
  | w :: ws => (1 <<< Index.rank (Index.centered w)) ||| maskOf ws

def shape (pat : Pattern) : Shape :=
  let xs := expand pat
  ⟨1,pat.length,4*xs.length-21*(pat.length+1),maskOf xs⟩

def singles (_defer : Unit := ()) := ((OpenSearch.short ++ OpenSearch.long).map shape).filter
  (fun s => decide (18 ≤ s.rows ∧ s.rows ≤ 28 ∧ 0 < s.score))

def restore (w : ShortHoles.Word) (pat : Pattern) := pat.map (Micro.rename (ShortHoles.labels w))
def firsts (_defer : Unit := ()) := ShortMotifs.prototypes.map shape
def placements (_defer : Unit := ()) := (List.range 5040).flatMap fun i =>
  ShortMotifs.prototypes.map fun pat => shape (restore (Index.word i) pat)

def combine (a b : Shape) : Shape := ⟨2,a.rows+b.rows,a.score+b.score,a.mask ||| b.mask⟩

def pairs (_defer : Unit := ()) := placements.flatMap fun b =>
  (firsts.filter (fun a => a.mask &&& b.mask == 0)).map fun a => combine a b

end Seven.Required
