import SevenPlus.Quick
namespace Seven.PositiveBridge.Strict
open WholeGate Quick

@[inline] def clear (W : Nat) (i v n size pay : Nat) : Bool :=
  v != i || n < 28 || pay < W ||
    let gain := (size:Int)-5*(n:Int)-6
    let cost := (n:Int)+1
    gain ≤ 0 || cost-4*gain < 25 || 72 < cost-2*gain || 137-cost+gain < 35

def move (c : Code) (W : Nat) (grid : Grid) (i : Nat) :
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
        clear W i u (n+1) (size+(k+1)) g &&
        (n+1 == 118 || move c W grid i f u (used ||| r.mask) (n+1) (size+(k+1)) g 6)
      (!r.distinct || used &&& r.mask != 0 ||
        (fit nxt.a && fit nxt.b && fit nxt.c && fit nxt.d && fit nxt.e)) &&
      move c W grid i f v used n size pay k

def verify (c : Code) (W : Nat) :=
  let grid := populate c
  (List.range 5040).all (fun i => move c W grid i 720 i 0 0 0 0 6)
end Seven.PositiveBridge.Strict
