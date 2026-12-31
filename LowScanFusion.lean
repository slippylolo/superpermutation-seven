import LowScanJoin
namespace Seven.LongScan
open Seven.Except (Bounds)

def dualTest (c : WholeGate.Code) (q : Task) (best : Int)
    (b f : Fast.Table) (hb hf : Nat → Int) (mm : Memo (List Move)) (v : Bounds) : Bool :=
  let g := target c 1
  let st := meet (rightStop c q 1 (leftRule b hb q 1 g))
                  (boundNext c q v (leftRule b hb q 2 g))
  if q.mode=1 then
    let a : Rule := ⟨f,hf,g-best,false,0⟩
    search a mm st (136-c.rows) q.last c.mask 0 q.drift c.rows 0
  else st c.mask 0 q.drift c.rows 0

theorem dualTest_eq (hk : v.k=1) (hd : v.debt=0) :
    dualTest c q best b f hb hf mm v =
      (test c q best b f hb hf mm 1 && boundTest c q best b f hb hf mm v) := by
  unfold dualTest test boundTest
  rw [hk,hd,Int.sub_zero]
  by_cases mode : q.mode=1
  · simp only [mode, ↓reduceIte,searchMeet,meet]
  · simp only [mode, ↓reduceIte,meet]

def dualAuto (c : WholeGate.Code) (r : Lead.Record) (steps : Nat) (v : Bounds) : Bool :=
  let q := task r (height r.size)
  let b := prepared c true
  let f := prepared c false
  let hb := (ceilings b c.mask steps).read
  let hf := (ceilings f c.mask steps).read
  let best := propose c q b hb
  let mm := menus f c.mask hf
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
  dualTest c q best b f hb hf mm v && test c q best b f hb hf mm 2

private theorem rearrange (a b c d : Bool) :
    (a && (b && d) && c) = (a && b && c && (a && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem dualAuto_eq (hk : v.k=1) (hd : v.debt=0) :
    dualAuto c r k v = (auto c r k && boundAuto c r k v) := by
  unfold dualAuto auto boundAuto
  dsimp only
  rw [dualTest_eq hk hd,rearrange]

def dualValid (c : WholeGate.Code) (r : Lead.Record) (g : Bounds) :=
  if 2*(c.cap:Int) < target c g.k - g.debt ∨
    (r.mode ≠ 1 ∧ (r.size < g.start ∨ r.drift < g.drift))
  then valid c r
  else dualAuto c r 4 g

theorem dualValid_eq (hk : v.k=1) (hd : v.debt=0) :
    dualValid c r v = (valid c r && boundValid c r v) := by
  unfold dualValid boundValid
  split
  next e => simp only [e,decide_true,Bool.true_or,Bool.and_true]
  next e => simp only [e,decide_false,Bool.false_or,valid,dualAuto_eq hk hd]
end Seven.LongScan
