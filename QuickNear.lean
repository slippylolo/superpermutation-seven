import NearSweep
import BatchRates
namespace Seven.LowLoss.Near
open Sprint WholeGate Slab

def weigh (c : Code) (n : Nat) := Charge.mk (c.p n) (c.p n == 0).toNat

@[inline] def add (x y : Charge) := Charge.mk (x.pay+y.pay) (x.zeros+y.zeros)

@[inline] def fill (c : Code) (base : Nat) (idx : Nat) (xs : Array Charge) :=
  let l := Bell.arcs.read idx
  let a := weigh c l.a
  let b := add a (weigh c l.b)
  let d := add b (weigh c l.c)
  let e := add d (weigh c l.d)
  let f := add e (weigh c l.e)
  let g := add f (weigh c l.f)
  ((((((xs.push ⟨0,base⟩).push a).push b).push d).push e).push f).push g

def gather (c : Code) (base : Nat) (xs : Array Charge) (start : Nat) : Nat → Array Charge
  | 0 => xs
  | n+1 => gather c base (fill c base start xs) (start+1) n

def quickGrid (c : Code) (base : Nat) :=
  gather c base (Array.emptyWithCapacity 35280) 0 5040

def flash (c : Code) (stop : Nat) (accept : Bits → Nat → Nat → Nat → Bool) :=
  let a := Search.mk (quickGrid c 7) c.unit accept stop
  (List.range 5040).all (fun v => walk a (key v 0) 720 0 0 (key v 6) (pack 0) 0 1)
end Seven.LowLoss.Near
