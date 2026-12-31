import BranchRear
import BatchRates
import ThirdBook
namespace Seven.LongScan

def goAhead : Joint := fun c need stop v x n =>
  let fees := Bell.fastTolls c
  let gate := Bell.solve c.unit c.cap fees 4
  (Bell.ranges && Bell.certify c.unit c.cap fees gate) &&
    Bell.run ⟨c.unit,need,fees,gate,stop,28⟩ v c.mask x n

end Seven.LongScan

namespace Seven.Except

def Third.fast (x : Third) :=
  match Lead.records[x.index]? with
  | none => false
  | some r =>
    let c := revised r x.card
    Sprint.payable c && swapTest c x.debt &&
      (LongScan.jointValid LongScan.goAhead c r x.debt x.best x.steps ||
        LongScan.swapValid c r x.debt x.best x.steps)

end Seven.Except
