import ExceptSweep
namespace Seven.Except
open Slab WholeGate LowLoss.Near

structure Ticket where
  index : Nat
  cost : Nat
  size : Nat
  mask : Nat

def agrees (x : Ticket) (s : Bits) (label C B : Nat) :=
  x.index == label && x.cost == C && x.size == B &&
    (List.range 720).all (fun i => x.mask.testBit i == contains s i)

def trial (ts : List Ticket) (c : Code) (h : Nat) :=
  close c h (fun s C B => ts.any (fun t=>agrees t s c.pieces C B))

def tickets (str : String) :=
  (str.splitOn "\n").filterMap (fun row =>
    match (row.splitOn " ").map (fun x => x.toNat?.getD 0) with
    | [i,c,b,m] => some (Ticket.mk i c b m)
    | _ => none)

def cheap (cuts : List Nat) (c : Code) := if cuts.contains c.pieces then 0 else 1500
end Seven.Except
