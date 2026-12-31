import FewTarget
namespace Seven.Cost137.Few.RichCard
open WholeGate

def peak (k : Nat) : Int := if k=2 then 17 else 19

def allowed (k m r y : Nat) : Int :=
  if m≠1 ∨ y<5 then -1 else if r=20 ∧ y=7 then peak k else (116 - (r:Int) + 2*y)/3

def fits (k : Nat) (c : Code) : Bool :=
  let b := allowed k c.pieces c.rows c.score
  let t := roomK k c b
  decide (b<0) || decide ((c.cap:Int) < t) ||
    (decide (0<t) && bound c (t-1).toNat)
end Seven.Cost137.Few.RichCard
