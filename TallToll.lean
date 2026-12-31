import PeakNumbers
import TallInputs
import SevenPlus.SoleTest
import SevenPlus.Tagged
namespace Seven.SoloTall

open SoloPeak (Card)

def test (n : Nat) (R : Int) (g : Card) :=
  let c := g.code
  let gas := g.reserve
  let table := Sole.stored (Dense.bwd 100000 c.cap c.p)
  decide (c.unit=100000 ∧ gas ≤ c.cap ∧ 100000*(136-(n:Int))+2*c.cap+R*c.excess < c.total+gas) &&
  Sprint.payable c &&
  Fast.all5 (fun j => Fast.scan table 1 720 (Index.next (Index.reverse 0) j) (Fast.bit 720) gas 0)

def all (n : Nat) (f : Lead.Path → Card) :=
  (patterns n).all (fun a => decide ((f a).code.mask = (Lead.mark a).mask ∧ (a.headD (0,0)).1=0)
    && test n (Lead.height a - 29) (f a))
end Seven.SoloTall
