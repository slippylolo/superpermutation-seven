import SevenPlus.LongTask
namespace Seven.LongScan
def highStop (c : WholeGate.Code) (q : Task) (k : Nat) (D : Int) : Check :=
  fun _ _ x n low =>
    decide (n < 29 ∨ D+x < 28 ∨
      (k=1 ∧ (n<40 ∨ D+x+n < 160)) ∨
      (q.mode=3 ∧ 2*c.rows<n+q.pos ∧ -(q.crest:Int)<low))

def highNext (c : WholeGate.Code) (q : Task) (k : Nat) (b : Rule) : Check :=
  fun used s D n _ =>
    decide (n < 21 ∨ D < 28 ∨ (k=1 ∧ D+136<160)) ||
    scan b (highStop c q k D) (136-n) (Index.reverse 0) used s 0 n 0

def highTest (c : WholeGate.Code) (q : Task) (best : Int)
    (b f : Fast.Table) (hb hf : Nat → Int) (mm : Memo (List Move)) (k : Nat) : Bool :=
  let g := target c k
  let st := highNext c q k (leftRule b hb q k g)
  if q.mode=1 then
    let a : Rule := ⟨f,hf,g-best,false,0⟩
    search a mm st (136-c.rows) q.last c.mask 0 q.drift c.rows 0
  else st c.mask 0 q.drift c.rows 0

def highGate (c : WholeGate.Code) (q : Task) (best : Int) (steps : Nat) : Bool :=
  let b := prepared c true
  let f := prepared c false
  let hb := (ceilings b c.mask steps).read
  let hf := (ceilings f c.mask steps).read
  let mm := menus f c.mask hf
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
  highTest c q best b f hb hf mm 2

def highAuto (c : WholeGate.Code) (rec : Lead.Record) (steps : Nat) : Bool :=
  let q := task rec (height rec.size)
  let b := prepared c true
  let f := prepared c false
  let hb := (ceilings b c.mask steps).read
  let hf := (ceilings f c.mask steps).read
  let best := propose c q b hb
  let mm := menus f c.mask hf
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
  highTest c q best b f hb hf mm 2

def highValid (c : WholeGate.Code) (rec : Lead.Record) := highAuto c rec 4
end Seven.LongScan
