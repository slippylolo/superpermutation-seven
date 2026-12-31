import HighWalk
namespace Seven.PositiveBridge.High

def guide (t : Fast.Table) (num den : Nat) (offer skip : Offer) : Nat → Search
  | 0,v,b,_,n,m,pre => stop offer v b n m pre
  | d+1,v,b,s,n,m,pre =>
    stop offer v b n m pre && (skip pre.reverse ||
    (List.range 6).all fun i => process t num den (guide t num den offer skip d) v b s n m pre (i+1))

def size (xs : Path) := (xs.map Prod.snd).sum

def possible (xs : Path) : Bool :=
  let n := xs.length
  let m := size xs
  decide (28 ≤ n ∧ 8*m < 43*n ∧ 21*n < 4*m ∧
    11*n ≤ 59+2*m ∧ 6*n ≤ 95+m) &&
  (List.range (n+1)).all fun i => decide (i*m ≤ n * size (xs.take i))

end Seven.PositiveBridge.High
