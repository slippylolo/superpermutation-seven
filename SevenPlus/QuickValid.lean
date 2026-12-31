import SevenPlus.QuickBounds
import SevenPlus.QuickArms
namespace Seven.SwiftArms
open LongScan
def speed (c : WholeGate.Code) (r : Lead.Record) :=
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
    swift c q best back front 1 && swift c q best back front 2
end Seven.SwiftArms
