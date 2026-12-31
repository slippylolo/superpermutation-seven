import Guide

namespace Seven.PositiveBridge.High
open Fast

def seed : Row := (0,6)

def ports (a : Row) : List (Nat × Bool) :=
  let w := ((Sole.stored plain).get a.1 a.2).last
  (List.range 5).map fun i => (Index.next w i,lock w i)

def widths (v : Nat) := (List.range 6).map fun k => (v,k+1)

def nextRows (a : Row) : Path :=
  (ports a).flatMap fun p =>
    (widths p.1).filter fun b => p.2 || (a.2 != 6 && b.2 != 6)

abbrev Arrivals := Std.HashMap Nat Path

def feed (m : Arrivals) (e : Nat × Row) :=
  m.insert e.1 (e.2 :: m.getD e.1 [])

def ingoing (_defer : Unit := ()) : List (Nat × Row) :=
  ((List.range 5040).flatMap widths).flatMap fun r =>
    (ports r).map fun p => (p.1,r)

def arrivals (_defer : Unit := ()) : Arrivals := ingoing.foldl feed {}

def prevRows (b : Row) : Path :=
  (arrivals.getD b.1 []).filter fun a => (nextRows a).contains b

end Seven.PositiveBridge.High
