import MarchFast
namespace Seven.Dash
open EndNames EndCost DTable
open Fleet (Board Book)
abbrev Walk := Nat → Board → UInt32 → UInt32 → UInt32 → UInt32 → Board

@[always_inline] def next (go : Walk) (old : MarchFast.Walk) (s fee D cut n f : UInt32)
    (v w a : Nat) (u : Board) : Board :=
 if w>6 ∨ a>1000000 then MarchFast.next old s.toNat fee.toNat D.toNat cut.toNat n.toNat f.toNat v w a u else
 let gross := D + 5*w.toUInt32
 if gross ≤ cut then u else
 let y := gross-cut
 let r := if w==5 then f+1 else f
 let j := n+r
 if j≤137 ∧ (38+r).toNat ≤ y.toNat + Tight.read MarchFast.room j.toNat then
   let money := s+a.toUInt32
   go v u (if money≤fee then 0 else money-fee) y n r
 else u

@[specialize] def side (t : @& Book) (b : Bool) (go : Walk) (old : MarchFast.Walk) (v : Nat) (u : Board)
    (s D n f : UInt32) : Board :=
 let extra := if b then t.unit.toUInt32 else 0
 if s≤extra ∨ (b=true ∧ D≤26) then u else
 let fee := t.unit.toUInt32+extra
 Breaker.go t (next go old s fee D (if b then 52 else 26) (n+(if b then 2 else 1)) f)
    u (if fee<s then 0 else (1+fee-s).toNat) b v

@[always_inline] def valid (cap bonus n f s D : UInt32) :=
 decide (s≤cap ∨ n<31 ∨ D<38+f ∨ n+f>137 ∨ (D+n<170 ∧ s≤cap+bonus))

def walk (t : @& Book) (bonus : UInt32) : Nat → Walk
 | 0,_,u,s,D,n,f => if valid t.cap.toUInt32 bonus n f s D then u else u.set 1024 true
 | k+1,v,u,s,D,n,f =>
   if valid t.cap.toUInt32 bonus n f s D then
     let a := side t false (walk t bonus k) (MarchFast.walk t bonus.toNat k) v u s D n f
     if a[1024] then a else side t true (walk t bonus k) (MarchFast.walk t bonus.toNat k) v a s D n f
   else u.set 1024 true

def testFront (d : Code) (u : Board) (t : @& Book) (bonus : Nat) :=
 let D := d.ceiling+d.offset
 let s := ((t.cap:Int)-d.x).toNat
 let f := count d.label
 decide (d.c.excess=0 ∧ 0≤D ∧ D≤1000000 ∧ t.cap≤1000000 ∧ bonus≤1000000 ∧
    t.unit≤1000000 ∧ d.cost≤137 ∧ f≤137 ∧ s≤1000000) &&
 !(walk t bonus.toUInt32 137 (Front.finalNode d.label) u s.toUInt32
        D.toNat.toUInt32 d.cost.toUInt32 f.toUInt32)[1024]
end Seven.Dash
