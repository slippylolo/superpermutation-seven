import SevenPlus.QuickValid
import LowStem
namespace Seven.SwiftArms
open LongScan Slab
open Except.Low (profile)

def beforeOld (D : Int) (n : Nat) :=
  decide (n < 21 ∨ D < minD 1 ∨ (1=1 ∧ D+136<160))
def beforeNew (D : Int) (n : Nat) :=
  decide (n < profile.start ∨ D < profile.drift ∨ D+profile.extent < 4*profile.least ∨ profile.extent < n)

def twoChecks (c : WholeGate.Code) (q : Task) (D : Int) (shortOrd shortLow : Bool) : Stop :=
  fun _ s x n y => (shortOrd || leftStop c q 1 D 0 s x n y) &&
                    (shortLow || boundStop c q profile D 0 s x n y)

def nextBoth (c : WholeGate.Code) (q : Task) (b : Thunk (Memo (List Motion))) : Stop :=
  let g := target c 1
  fun used s D n _ =>
    let a := beforeOld D n
    let e := beforeNew D n
    (a && e) ||
      launch ⟨b.get,g,lo q 1,true,twoChecks c q D a e⟩ (Index.reverse 0) used s 0 n

def coupled (c : WholeGate.Code) (q : Task) (best : Int)
    (b f : Thunk (Memo (List Motion))) :=
  launch ⟨f.get,target c 1-best,0,false,nextBoth c q b⟩ q.last (pack c.mask) 0 q.drift c.rows

def combo (c : WholeGate.Code) (r : Lead.Record) :=
  let q := task r (height r.size)
  let b := prepared c true
  let hb := (high b c.mask 4).read
  let best := propose c q b hb
  let back := Thunk.mk fun _ => backMenu b c.mask hb
  let front := Thunk.mk fun _ =>
    let f := prepared c false
    frontMenu f c.mask (high f c.mask 4).read
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
    coupled c q best back front && swift c q best back front 2

def fused (c : WholeGate.Code) (r : Lead.Record) :=
  if r.mode=1 then combo c r else speed c r && LongScan.boundValid c r profile
end Seven.SwiftArms
