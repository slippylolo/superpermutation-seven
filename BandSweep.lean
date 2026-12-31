import SevenPlus.Sprint

namespace Seven.LowLoss.Band
open Sprint Slab WholeGate

@[inline] def back (first x : Nat) := first ≤ x && x ≤ first+6
@[inline] def returns (first : Nat) (t : Sprint.Node) :=
  back first t.a || back first t.b || back first t.c || back first t.d || back first t.e

def entry (c : Code) (v k : Nat) : Sprint.Charge :=
  if k=0 then ⟨0,7⟩ else costs c v k

structure Search where
  pay : Array Sprint.Charge
  unit : Nat
  accept : Nat → Nat → Nat → Bool
  stop : Nat

def walk (a : @& Search) (first fuel depth count i : Nat)
    (seen : @& Bits) (zeros gas : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel+1 =>
    if h : i < a.pay.size then
      let r := a.pay[i]
      let u := a.unit
      if gas+r.pay ≤ u || r.zeros == 7 then true else
      if j : i < graph.size then
        let t := graph[i]
        let z := zeros+r.zeros
        let doStep :=
          if z > 1 then true else
          if overlap seen t.mark then true else
          let q := gas+r.pay-u
          let s := join seen t.mark
          let n := depth+1
          let b := count+(i%7)
          (n<2 || !returns first t || a.accept (n+1) b q) &&
          (n == a.stop || (walk a first fuel n b t.a s z q && walk a first fuel n b t.b s z q &&
            walk a first fuel n b t.c s z q && walk a first fuel n b t.d s z q &&
            walk a first fuel n b t.e s z q))
        doStep && walk a first fuel depth count (i-1) seen zeros gas
      else false
    else false

def setup (c : Code) (stop : Nat) (accept : Nat → Nat → Nat → Bool) :=
  Search.mk (grid (entry c)) c.unit accept stop

def checkUpTo (c : Code) (stop : Nat) (accept : Nat → Nat → Nat → Bool) :=
  let a := setup c stop accept
  (List.range 5040).all (fun v => walk a (key v 0) 720 0 0 (key v 6) (pack 0) 0 1)

def checkWith (c : Code) := checkUpTo c 71

def allowed (limit minCost minLoss cost size gas : Nat) :=
  decide (cost < minCost ∨ 5*cost+1 < size+minLoss ∨ gas ≤ 1+limit)

def check (c : Code) (limit minCost minLoss : Nat) :=
  decide (3 ≤ minCost) && checkWith c (allowed limit minCost minLoss)
end Seven.LowLoss.Band
