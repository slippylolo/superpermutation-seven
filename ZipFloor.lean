import ZipFunds
import SevenPlus.LongWalk
namespace Seven.PositiveBridge.High.Floor
open Sprint WholeGate Quick
def cash (c : Code) (v k : Nat) : Charge :=
  ⟨LongScan.payments (fun i=>floorPrice c ((Fast.tag c.p ∘ klass) i)) v k,
    (costs c v k).zeros⟩
def rows (c : Code) := Vector.ofFn fun i : Fin 35280 =>
  let r := cash c (i.val/7) (i.val%7)
  UInt32.ofNat (min 400000000 r.pay * 8 + min 7 r.zeros)
def verify (c : Code) :=
  Ridge.checked && decide (c.cap ≤ c.unit ∧ c.unit ≤ 100000000) &&
    Ridge.search c (rows c)
end Seven.PositiveBridge.High.Floor
