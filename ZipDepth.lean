import Zippy
namespace Seven.PositiveBridge.High.Zip
open Slab

def atZero (v : Nat) (b : Bool) := if v==0 && b then 0 else 20000000

def limitStep (num den : Nat) (get : Nat → Bool → Nat) (v : Nat) (b : Bool) :=
  let limit (k : Nat) := ((node v k).out.map fun a=>num+get a.next a.ready-den*k).foldr min 20000000
  (((List.range (if b then 6 else 5)).map fun i=>limit (i+1)).foldr min (atZero v b))

def table (get : Nat → Bool → Nat) := Array.ofFn fun x : Fin 10080=>get (x/2) (x.val%2==1)
def offset (v : Nat) (b : Bool) := 2*v+b.toNat
@[inline] def read (a : @& Array Nat) (v : Nat) (b : Bool) := a[offset v b]?.getD 0

def horizon (num den : Nat) : Nat → Array (Array Nat)
  | 0=> #[table atZero]
  | k+1=>
    let p:=horizon num den k
    p.push (table (limitStep num den (read (p[k]?.getD #[]))))

@[inline] def credit (x : @& Array (Array Nat)) (d v : Nat) (b : Bool) :=
  if h:d<x.size then read x[d] v b else 0

def sprint (bounded : Bool) (bank : @& Array (Array Nat)) (offer : Offer) (num den : Nat) : Nat → Go
  | 0,v,b,_,n,m,_,pre => stop offer v b n m pre
  | i+1,v,b,h,n,m,top,pre =>
    let steps:=if bounded then min (i+1) (top-n) else i+1
    (decide (steps<bank.size) && decide (den*m<num*n+credit bank steps v b)) ||
      (stop offer v b n m pre &&
        ((bounded && decide (top≤n)) || loop bounded (sprint bounded bank offer num den i) num den v b h n m top pre))
def attempt (bounded : Bool) (offer : Offer) (num den depth top : Nat) :=
  sprint bounded (horizon num den 9) offer num den depth 0 true (pack 0) 0 0 top []
end Seven.PositiveBridge.High.Zip
