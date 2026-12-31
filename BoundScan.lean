import SevenPlus.LongTask
namespace Seven.Except
structure Bounds where
  k : Nat
  drift : Int
  least : Int
  most : Int
  extent : Nat
  debt : Int
  start : Nat
end Seven.Except

namespace Seven.LongScan
open Seven.Except (Bounds)
def boundStop (c : WholeGate.Code) (q : Task) (v : Bounds) (D : Int) : Check :=
  fun _ _ x n low =>
    decide (n < 29 ∨ D+x < v.drift ∨
      D+x+n < 4*v.least ∨ 4*v.most < D+x+n ∨ v.extent<n ∨
      (q.mode=3 ∧ 2*c.rows<n+q.pos ∧ -(q.crest:Int)<low))

def boundNext (c : WholeGate.Code) (q : Task) (v : Bounds) (b : Rule) : Check :=
  fun used s D n _ =>
    decide (n < v.start ∨ D < v.drift ∨ D+v.extent < 4*v.least ∨ v.extent < n) ||
    scan b (boundStop c q v D) (136-n) (Index.reverse 0) used s 0 n 0

def boundTest (c : WholeGate.Code) (q : Task) (best : Int)
    (b f : Fast.Table) (hb hf : Nat → Int) (mm : Memo (List Move)) (v : Bounds) : Bool :=
  let g := target c v.k - v.debt
  let st := boundNext c q v (leftRule b hb q 2 g)
  if q.mode=1 then
    let a : Rule := ⟨f,hf,g-best,false,0⟩
    search a mm st (136-c.rows) q.last c.mask 0 q.drift c.rows 0
  else st c.mask 0 q.drift c.rows 0

def boundGate (c : WholeGate.Code) (q : Task) (best : Int) (steps : Nat) (v : Bounds) : Bool :=
  let b := prepared c true
  let f := prepared c false
  let hb := (ceilings b c.mask steps).read
  let hf := (ceilings f c.mask steps).read
  let mm := menus f c.mask hf
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
  boundTest c q best b f hb hf mm v

def boundAuto (c : WholeGate.Code) (rec : Lead.Record) (steps : Nat) (v : Bounds) : Bool :=
  let q := task rec (height rec.size)
  let b := prepared c true
  let f := prepared c false
  let hb := (ceilings b c.mask steps).read
  let hf := (ceilings f c.mask steps).read
  let best := propose c q b hb
  let mm := menus f c.mask hf
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
  boundTest c q best b f hb hf mm v

def boundValid (c : WholeGate.Code) (rec : Lead.Record) (g : Bounds) :=
  decide (2*(c.cap:Int) < target c g.k - g.debt ∨
    (rec.mode ≠ 1 ∧ (rec.size < g.start ∨ rec.drift < g.drift))) || boundAuto c rec 4 g
end Seven.LongScan
