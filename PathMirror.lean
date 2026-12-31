import LowFastArm
import RearFees
import PathRear
namespace Seven.Bell
open WholeGate Slab SwiftArms LongScan
open Except.Low (profile)

structure Kit where
  gate : Array Int
  fees : Array Int
  ok : Bool

def kit (c : Code) (rounds : Nat) :=
  let fees := rearTolls c
  let gate := Rear.solve c.unit c.cap fees rounds
  Kit.mk gate fees (Rear.ranges && Rear.certify c.unit c.cap fees gate)

def reply (c : Code) (q : Task) (z : Kit) (k : Nat) (g D : Int) (n : Nat) : Rear.Engine :=
  let st := if k=1 then twoChecks c q D (beforeOld D n) (beforeNew D n)
      else fun _ s x n _ => leftStop c q 2 D 0 s x n 0
  ⟨c.unit,g,z.fees,z.gate,st, minD k-D⟩

def stereoStop (c : Code) (q : Task) (z : Kit) (lo hi g h : Int) : Stop :=
  fun u s x n _ =>
  (x<24 || s<lo || (beforeOld x n && beforeNew x n) ||
    (Rear.run (reply c q z 1 g x n) u s n)) &&
  (s<hi || n<21 || x<22 || (Rear.run (reply c q z 2 h x n) u s n))
def zero (c : Code) (z : Kit) : Rear.Engine :=
  ⟨c.unit,1,z.fees,z.gate,fun _ _ _ _ _ => false,-2856⟩

def twinMatch (c : WholeGate.Code) (r : Lead.Record) (iters : Nat) :=
  if r.mode=1 then
    let q := task r (height r.size)
    let z := kit c iters
    let fees := fastTolls c
    let gate := solve c.unit c.cap fees iters
    let g := target c 1
    let h := target c 2
    z.ok && Rear.run (zero c z) (pack c.mask) 0 0 &&
      (ranges && certify c.unit c.cap fees gate) &&
      run ⟨c.unit,min g h,fees,gate,stereoStop c q z g h g h,22⟩ q.last c.mask q.drift c.rows
  else false
end Seven.Bell
