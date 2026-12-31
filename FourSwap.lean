import SevenPlus.Sprint
import SevenPlus.IndexRules
namespace Seven.LowFour.Swap
open WholeGate

def partner (i : Nat) : Nat :=
  let w := Index.word i
  Index.rank {w with e := w.f, f := w.e}

def ids (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => Quick.klass i :: ids (Index.turn i) k

structure Pair where
  lhs : List Nat
  rhs : List Nat
  first : List Nat
  second : List Nat

def item (i : Nat) : Pair :=
  let j := partner i
  ⟨ids i 5,ids j 5,ids i 6,ids j 6⟩

def pairs := (List.range 5040).map item

def pay (c : Code) : List Nat → Nat
  | [] => 0
  | i::is => c.p i + pay c is

def contact (c : Code) (l : List Nat) := l.any fun i => c.p i == 0

def valid (c : Code) (r : Pair) :=
  decide (pay c r.lhs + pay c r.rhs ≤ 2*c.unit + 2*(c.unit-c.cap)) ||
    (contact c r.first && contact c r.second)

def screen (c : Code) := decide (3*c.cap ≤ 2*c.unit) || pairs.all (valid c)
end Seven.LowFour.Swap
