import SevenPlus.Slab
import ExceptLimits
namespace Seven.LongScan
open Slab

def seenMask (v k : Nat) := pack (backwardGeometry.get v k).mask
def seenGrid := Sole.read (Sole.grid 7 seenMask) seenMask
abbrev BitsCheck := Bits → Int → Int → Nat → Int → Bool

@[specialize] def layers (a : Rule) (continueAt : Nat → BitsCheck)
    (v : Nat) (u : @& Bits) (s x : Int) (n : Nat) (low : Int) : Nat → Bool
  | 0 => true
  | k+1 =>
    let r := a.t.get v (k+1)
    let y := x+4*(k+1:Int)-21
    let z := s+r.pay-(a.t.unit:Int)
    if z+a.t.m < a.need then true
    else (!a.allow y || !r.distinct ||
      let mask := seenGrid v (k+1)
      overlap u mask ||
      continueAt r.last (join u mask) z y (n+1) (min low y)) &&
      layers a continueAt v u s x n low k

def drill (a : Rule) (stop : Check) : Nat → Nat → BitsCheck
  | 0 => fun _ _ s x n low => decide (s<a.need) || stop 0 s x n low
  | k+1 => fun v used s x n low =>
    (decide (s<a.need) || stop 0 s x n low) &&
    Fast.all5 (fun j =>
      let w := a.t.next v j
      decide (s+a.high w < a.need) || layers a (drill a stop k) w used s x n low 6)
end Seven.LongScan
