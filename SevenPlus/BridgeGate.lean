import SevenPlus.BridgePrice
import SevenPlus.WholeGate
namespace Seven.BridgePrice

def gate (z : Pairs.Pair) (c : WholeGate.Code) (dir : Bool) : Bool :=
  let a := Pairs.left z.a
  let b := Pairs.right z.b z.k
  c.excess == 0 && c.mask == Pairs.mask (Pairs.hits (a++b)) &&
    check c.p c.unit c.cap c.total a b dir

end Seven.BridgePrice
