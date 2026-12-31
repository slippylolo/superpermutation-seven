import OrbitFees
namespace Seven.PositiveBridge.High.Orbit
open WholeGate

abbrev Approval := Code → Bool
inductive Order
  | split (back : Bool)
  | free (rule : Nat)
  | priced (rule : Nat) (card : Code)

abbrev Table := Std.HashMap (Path × Path) Order

structure Program where
  lead : Path
  plan : Table
  extra : List Code

def coversMask (f : Code) (xs : Path) := f.mask &&& (Lead.mark xs).mask == f.mask
def arrived (ok : Approval) (cards : List Code) (xs : Path) :=
  !possible xs || cards.any (fun f=>coversMask f xs && decide (total f xs<due f) && ok f)

def tune (w : Walk) (k : Nat) := {w with factor:= if k=5 then 7500 else if k=4 then 4000 else 1250}

def script (ok : Approval) (z : Program) (w : Walk) : Nat → Side → Side → Nat → Nat → Bool
  | 0,_,_,_,_=>false
  | n+1,a,b,u,v=>
    let op:=z.plan.getD (a.more,b.more) (.free 2)
    let p:=z.lead++a.more.reverse
    let t:=b.more
    match op with
    | .split back =>
      finish w a b v &&
      (if back then
        (moves w true b a u v).all fun j=>script ok z w n a (step b j) (u|||shadow j.row) j.band
      else
        (moves w false a b u v).all fun j=>script ok z w n (step a j) b (u|||shadow j.row) j.band)
    | .free k=>run (free w.grid p t (arrived ok z.extra) k) p t
    | .priced k c=>coversMask c (t++p) && ok c &&
        charged (tune (priced w.grid p t c (arrived ok z.extra) k) k) p t c

def inspect (ok : Approval) (grid : Field) (z : Program) :=
  let p:=z.lead
  let w:=free grid p [] (arrived ok z.extra) 2
  let g:=limits grid p []
  !p.isEmpty && (g==0 || script ok z w 136 (left p) (right []) (reservations p) g)

def test (ok : Approval) (ex : Bool) (zs : List Program) :=
  let field:=build ex
  zs.all (inspect ok field)
end Seven.PositiveBridge.High.Orbit
