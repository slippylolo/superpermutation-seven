import Strict
namespace Seven.PositiveBridge.Escape
open Quick WholeGate

def move (accept : Nat → Nat → Bool) (c : Code) (W : Nat) (grid : Grid) (i : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_,_,_ => false
  | _+1,_,_,_,_,_,0 => true
  | f+1,v,used,n,size,pay,k+1 =>
    let r := atRow c grid v (k+1)
    let z := pay+r.pay
    if z ≤ c.unit then true
    else
      let nxt := targets r.last
      let g := z-c.unit
      let fit := fun u =>
        (Strict.clear W i u (n+1) (size+(k+1)) g || accept (n+2) (used ||| r.mask)) &&
        (n+1 == 118 || move accept c W grid i f u (used ||| r.mask) (n+1) (size+(k+1)) g 6)
      (!r.distinct || used &&& r.mask != 0 ||
        (fit nxt.a && fit nxt.b && fit nxt.c && fit nxt.d && fit nxt.e)) &&
      move accept c W grid i f v used n size pay k

def verify (accept : Nat → Nat → Bool) (c : Code) (W : Nat) :=
  let grid := populate c
  (List.range 5040).all (fun i => move accept c W grid i 720 i 0 0 0 0 6)
end Seven.PositiveBridge.Escape
