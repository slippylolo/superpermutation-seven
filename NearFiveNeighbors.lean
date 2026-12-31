import NearFiveChecks
namespace Seven.NearFive
abbrev Card := Nat × Nat

def grade (a : Card) := 3*(a.1+1)%8
def indices (a : Card) := (List.range 720).filter a.2.testBit
def base (k i : Nat) := MovePrice.index (Index.word k) false (Index.word i)
private def cache (_defer : Unit := ()) := ZeroLoss.cache 720 base
def move := ZeroLoss.lookup cache base
theorem move_eq : move = base := ZeroLoss.lookup_cache 720 base

def pack : List Nat → Nat
  | [] => 0
  | i::is => (1 <<< i) ||| pack is

def restore (k : Nat) (b : Card) : Card := (b.1,pack ((indices b).map (move k)))

def core (_defer : Unit := ()) := (List.range 720).filter fun i => patterns.all (fun b => decide (grade b ≤ 1) == false || b.2.testBit i)
def clear (a : Card) (src : List Nat) (k : Nat) :=
  src.all (fun i => !(a.2.testBit (move k i)))

def neighbors (a : Card) : List Card :=
  let allowed := (List.range 5040).filter (clear a core)
  patterns.flatMap fun b =>
    if grade a + grade b ≤ 5 ∧ grade b ≤ 1 then
      (allowed.filter (clear a (indices b))).map (fun k => restore k b)
    else []

def testAt (a : Card) : Bool :=
  let ns := neighbors a
  ns.all fun b => decide (a.1 + b.1 ≤ 69) &&
    ns.all (fun c => decide (grade a+grade b+grade c ≤ 5 → b.2 &&& c.2 ≠ 0))
end Seven.NearFive
