import SevenPlus.LongMenu
namespace Seven.LongScan

structure Task where
  last : Nat
  crest : Nat
  pos : Nat
  mode : Nat
  drift : Int
  maxHeight : Int
  deriving Inhabited

def minD (k : Nat) : Int := if k = 1 then 24 else 22

def target (c : WholeGate.Code) (k : Nat) : Int :=
  c.total + (c.unit:Int)*((c.rows:Int)-136) + ((k:Int)-1)*((c.unit:Int)-c.cap)

def leftStop (c : WholeGate.Code) (q : Task) (k : Nat) (D : Int) : Check :=
  fun _ _ x n low =>
    decide (n < 29 ∨ D+x < minD k ∨
      (k=1 ∧ (n<40 ∨ D+x+n < 160)) ∨
      (q.mode=3 ∧ 2*c.rows<n+q.pos ∧ -(q.crest:Int)<low))

def lo (q : Task) (k : Nat) : Int :=
  if q.mode=3 then minD k-q.drift-q.maxHeight else -2856

def leftRule (t : Fast.Table) (h : Nat → Int) (q : Task) (k : Nat) (g : Int) : Rule :=
  ⟨t,h,g,true,lo q k⟩

def rightStop (c : WholeGate.Code) (q : Task) (k : Nat) (b : Rule) : Check :=
  fun used s D n _ =>
    decide (n < 21 ∨ D < minD k ∨ (k=1 ∧ D+136<160)) ||
    scan b (leftStop c q k D) (136-n) (Index.reverse 0) used s 0 n 0

def estimate (t : Fast.Table) (h : Nat → Int) (best : Int) : Rule :=
  ⟨t,h,best+1,true,-2856⟩

def never : Check := fun _ _ _ _ _ => false

def test (c : WholeGate.Code) (q : Task) (best : Int)
    (b f : Fast.Table) (hb hf : Nat → Int) (mm : Memo (List Move)) (k : Nat) : Bool :=
  let g := target c k
  let st := rightStop c q k (leftRule b hb q k g)
  if q.mode=1 then
    let a : Rule := ⟨f,hf,g-best,false,0⟩
    search a mm st (136-c.rows) q.last c.mask 0 q.drift c.rows 0
  else st c.mask 0 q.drift c.rows 0

def gate (c : WholeGate.Code) (q : Task) (best : Int) (steps : Nat) : Bool :=
  let b := prepared c true
  let f := prepared c false
  let hb := (ceilings b c.mask steps).read
  let hf := (ceilings f c.mask steps).read
  let mm := menus f c.mask hf
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
  test c q best b f hb hf mm 1 && test c q best b f hb hf mm 2
end Seven.LongScan
