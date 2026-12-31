import NearSweep
import SevenPlus.LongTask
namespace Seven.NearTri
open LowLoss WholeGate
def maskOf (i : Nat) :=
  if i=15014 then 19289353035713285845482160955518955942806287644073597222356573730551761442374081969934298781262344995745661766253376588593759397985805402972500116369603856324114407169903440061687565987137634095098494976
  else 20711785112346720684761398734614700139206933931826071481551233752292906210416569438457655992016244054025657359528334097337234703861892243044523424244210135448732357230662832023426626543565730968297608013326319616
def rise (i : Nat) :=
  if i=5820 then 3467 else if i=6239 then 7158 else if i=15011 then 2547 else 1665
def special := [5820,6239,15011,15014]
def wide (c : Code) := {c with mask := c.mask ||| maskOf c.pieces, cap := c.cap+rise c.pieces}
def matchAt (c : Code) (m : Slab.Bits) (C B g : Nat) :=
  decide (¬ (C=11 ∧ B=48 ∨ C=14 ∧ B=68)) || decide (g ≤ 1+c.unit-c.cap) ||
  (decide (g ≤ 1+c.unit-c.cap+rise c.pieces) &&
    (List.range 720).all (fun i => (maskOf c.pieces).testBit i == Near.contains m i))

def rerun (c : Code) (r : Lead.Record) :=
  (List.range 720).any (fun i => c.mask.testBit i && (maskOf c.pieces).testBit i) &&
  Near.checkUpTo c 13 (matchAt c) && LongScan.valid (wide c) r
end Seven.NearTri
