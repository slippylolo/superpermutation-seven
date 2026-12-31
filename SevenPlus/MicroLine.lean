import SevenPlus.WholeGate
namespace Seven.MicroGate
open WholeGate

def flag (c : Code) (i : Nat) := if c.mask.testBit i then 0 else 1

def lineAt (c : Code) (i : Nat) : Bool :=
  !(Fast.reference Index.cls (flag c) (6*i) 6).distinct ||
    let pay := (Fast.reference Index.cls c.p (6*i) 6).pay
    (List.range 6).all fun j => decide (pay ≤ c.unit+c.excess+c.p (Index.cls (6*i+j)))

def lineCheck (c : Code) := (List.range 840).all (lineAt c)
end Seven.MicroGate
