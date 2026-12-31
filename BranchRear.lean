import ExceptFused
import ExceptDrill
namespace Seven.LongScan
def rear (c : WholeGate.Code) (q : Task) (one two best : Int)
    (b : Fast.Table) (hb : Nat → Int) : BitsCheck :=
  fun used s D n _ =>
    let g := swing one two D n
    decide (n<21 ∨ D<28 ∨ 133<n ∨ s+best<g) ||
    drill (leftRule b hb q 2 g) (swapStop c q one two D n)
      (133-n) (Index.reverse 0) used s 0 n 0

abbrev Joint := WholeGate.Code → Int → BitsCheck → Nat → Int → Nat → Bool

def jointGate (front : Joint) (c : WholeGate.Code) (q : Task)
    (best0 : Option Nat) (steps : Nat) (one two : Int) :=
  let b := prepared c true
  let hb := (limits b c.mask steps).read
  if q.mode=1 then
    let best := match best0 with | some t => (t:Int) | none => propose c q b hb
    (decide ((c.cap:Int) ≤ best) || drill (estimate b hb best) never (133-c.rows)
      (Index.reverse 0) (Slab.pack c.mask) 0 0 0 0) &&
    front c (min one two-best) (rear c q one two best b hb) q.last q.drift c.rows
  else swapNext c q one two c.cap b hb c.mask 0 q.drift c.rows 0

def jointValid (front : Joint) (c : WholeGate.Code) (rec : Lead.Record) (debt : Nat)
    (best0 : Option Nat) (steps : Nat) :=
  let one := target c 1 - debt
  let two := target c 2 - debt
  decide (2*(c.cap:Int) < min one two ∨
    (rec.mode≠1 ∧ (rec.drift<28 ∨ (c.cap:Int)<swing one two rec.drift rec.size))) ||
    jointGate front c (task rec (height rec.size)) best0 steps one two
end Seven.LongScan
