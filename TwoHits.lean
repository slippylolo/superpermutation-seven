import LeadRear
import SevenPlus.Sprint
namespace Seven.PositiveBridge.High.Hits
open Fast

def raw (back : Bool) (v k : Nat) : Path :=
  if back then prevRows (v,k) else nextRows (v,k)
def ahead (_defer : Unit := ()) := Sole.grid 7 (raw false)
def behind (_defer : Unit := ()) := Sole.grid 7 (raw true)
def neighbors (back : Bool) := Sole.read (if back then behind else ahead) (raw back)

structure Search where
  back : Bool
  num : Nat
  den : Nat
  t : Table

def correct (c : Search) (n m : Nat) :=
  if c.back then decide (m*c.den ≤ n*c.num) else decide (n*c.num ≤ m*c.den)

def test (c : Search) : Nat → Row → Nat → Nat → Nat → Int → Bool
  | 0,_,_,_,_,d => decide (d≤0)
  | i+1,a,u,n,m,d =>
    decide (d≤0) || (neighbors c.back a.1 a.2).all (fun r =>
      !correct c (n+1) (m+r.2) || (u &&& shadow r != 0) ||
        test c i r (u ||| shadow r) (n+1) (m+r.2) (d+weight c.t r))

structure Plan where
  lead : Path
  card : WholeGate.Code
  index : Nat
  front : Nat
  rear : Nat
  x : Int
  y : Int

def forward (t : Table) : Search := ⟨false,5251,1000,t⟩
def backward (j : Nat) (p : Path) (t : Table) : Search :=
  if j=0 then ⟨true,16,3,t⟩ else ⟨true,size (p.take j),(p.take j).length,t⟩

def certify (f : WholeGate.Code) :=
  !f.mixed && Sprint.payable f && f.excess == 0 && saves f

def block (s : Plan) :=
  let p := s.lead
  let f := s.card
  let t := Sole.stored f.ordinary
  let used := reservations p
  decide (p ≠ [] ∧ p.length + s.front + s.rear ≤ 32) && fits f p &&
  decide ((payments f.ordinary p:Int)+s.x+s.y < owed f p false) &&
  test (forward t) s.front (endpoint seed p) used p.length (size p) (-s.x) &&
  test (backward s.index p t) s.rear seed used 0 0 (-s.y) && certify f

end Seven.PositiveBridge.High.Hits
