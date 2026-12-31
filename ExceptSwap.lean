import FourSwap
namespace Seven.Except
open LowFour.Swap WholeGate

def swapMoney (c : Code) (debt : Nat) (r : Pair) :=
  let limit := 2*c.unit+debt
  let due := pay c r.lhs + pay c r.rhs
  decide (due ≤ limit) || (contact c r.first && contact c r.second) ||
    (r.lhs++r.rhs).all (fun i => decide (due ≤ limit+c.p i)) ||
    (r.lhs++r.rhs).any (fun i => c.p i == 0 &&
      (r.lhs++r.rhs).any (fun j => j != i && c.p j == 0))

def swapTest (c : Code) (debt : Nat) := pairs.all (swapMoney c debt)
end Seven.Except
