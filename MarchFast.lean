import Breaker

namespace Seven.MarchFast
open EndNames EndCost DTable
open Fleet (Board Book)

def room := EndCost.build 138 (fun k => (budget.read (137-k)).toNat)
abbrev Walk := Nat → Board → Nat → Nat → Nat → Nat → Board

@[always_inline] def next (go : Walk) (s fee D cut n f v w a : Nat) (u : Board) : Board :=
 let y := D+5*w-cut
 let r := f + (w==5).toNat
 if 0<y ∧ n+r≤137 ∧ 38+r≤y+Tight.read room (n+r) then
   go v u (s+a-fee) y n r
 else u

@[specialize] def side (t : @& Book) (b : Bool) (go : Walk) (v : Nat) (u : Board)
    (s D n f : Nat) : Board :=
 let extra := if b then t.unit else 0
 if s≤extra ∨ (b=true ∧ D≤26) then u else
 let fee := t.unit+extra
 Breaker.go t (next go s fee D (if b then 52 else 26) (n+bump b) f)
    u (1+fee-s) b v

@[always_inline] def valid (cap bonus n f s D : Nat) :=
 decide (s≤cap ∨ n<31 ∨ D<38+f ∨ n+f>137 ∨ (D+n<170 ∧ s≤cap+bonus))

def walk (t : @& Book) (bonus : Nat) : Nat → Walk
 | 0,_,u,s,D,n,f => if valid t.cap bonus n f s D then u else u.set 1024 true
 | k+1,v,u,s,D,n,f =>
   if valid t.cap bonus n f s D then
     let a := side t false (walk t bonus k) v u s D n f
     if a[1024] then a else side t true (walk t bonus k) v a s D n f
   else u.set 1024 true

def testFront (d : Code) (u : Board) (t : @& Book) (bonus : Nat) :=
 let D := d.ceiling+d.offset
 decide (d.c.excess=0 ∧ 0≤D) &&
 !(walk t bonus 137 (Front.finalNode d.label) u ((t.cap:Int)-d.x).toNat
        D.toNat d.cost (count d.label))[1024]
end Seven.MarchFast
