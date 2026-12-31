import ZipDepth
namespace Seven.PositiveBridge.High.Zip
@[always_inline] def arrive (offer : @& Offer) (v : Nat) (allow : Bool)
    (len mass : Nat) (pre : @& Path) :=
  if v=0 ∧ allow ∧ 21 ≤ len ∧ 5*len+7 ≤ mass then offer pre.reverse else true

open Slab
@[always_inline] def peek (a : Array (Array α)) (f : Nat → Nat → α) (i j : Nat) : α :=
  if h : i < a.size then
    if h' : j < a[i].size then a[i][j] else f i j
  else f i j

@[always_inline] def pool (bounded : Bool) (go : Go) (v k : Nat) (seen : @& Bits) (n m top : Nat)
    (pre : @& Path) :=
    let r:=peek graph entries v k
    if overlap seen r.mark then true else
    let mx:= if bounded then min top (peek Flux.cache Flux.maxLength (n+1) (m+k)) else top
    if bounded && decide (mx≤n) then true else
    let trail:=r.row::pre
    let new:=join seen r.mark
    r.out.all fun a=>go a.next a.ready new (n+1) (m+k) mx trail

def breeze (bounded : Bool) (bank : @& Array (Array Nat)) (offer : @& Offer) (num den : Nat) :
    Nat → Nat → Bool → (@& Slab.Bits) → Nat → Nat → Nat → (@& Path) → Bool
  | 0,v,b,_,n,m,_,pre => arrive offer v b n m pre
  | i+1,v,b,h,n,m,top,pre =>
    let steps:=if bounded then min (i+1) (top-n) else i+1
    (decide (steps<bank.size) && decide (den*m<num*n+credit bank steps v b)) ||
      (arrive offer v b n m pre &&
        ((bounded && decide (top≤n)) ||
          let target := num*(n+1)
          decide (target>den*(m+6)) || ((!b || pool bounded (breeze bounded bank offer num den i) v 6 h n m top pre) &&
          (decide (target>den*(m+5)) || (pool bounded (breeze bounded bank offer num den i) v 5 h n m top pre &&
          (decide (target>den*(m+4)) || (pool bounded (breeze bounded bank offer num den i) v 4 h n m top pre &&
          (decide (target>den*(m+3)) || (pool bounded (breeze bounded bank offer num den i) v 3 h n m top pre &&
          (decide (target>den*(m+2)) || (pool bounded (breeze bounded bank offer num den i) v 2 h n m top pre &&
          (decide (target>den*(m+1)) || pool bounded (breeze bounded bank offer num den i) v 1 h n m top pre))))))))))))

theorem breeze_eq (bounded : Bool) (bank : Array (Array Nat)) (offer : Offer) (num den i : Nat) :
    breeze bounded bank offer num den i = sprint bounded bank offer num den i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext v b h n m top pre
    rw [breeze,sprint,ih]
    simp only [show pool=take by rfl]
    rfl
end Seven.PositiveBridge.High.Zip
