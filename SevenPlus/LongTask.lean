import SevenPlus.LongGate
import SevenPlus.LeadSearch
namespace Seven.LongScan

def task (rec : Lead.Record) (H : Int) : Task :=
  ⟨rec.last,rec.crest,rec.pos,rec.mode,rec.drift,H⟩

def height (n : Nat) : Int :=
  if n ≤ 22 then 28 else if n=23 then 29 else if n ≤ 25 then 32 else 3*n

def validWith (c : WholeGate.Code) (rec : Lead.Record) (best : Int) (steps : Nat) :=
  gate c (task rec (height rec.size)) best steps

def bisect (ok : Nat → Bool) (lo hi : Nat) : Nat → Nat
  | 0 => hi
  | n+1 =>
    if hi ≤ lo+1 then hi
    else
      let m := (lo+hi)/2
      if ok m then bisect ok lo m n else bisect ok m hi n

def propose (c : WholeGate.Code) (q : Task) (b : Fast.Table) (hb : Nat → Int) : Int :=
  let ok := fun (i : Nat) => scan (estimate b hb i) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0
  if q.mode≠1 || ok 0 then 0 else bisect ok 0 c.cap 17

def auto (c : WholeGate.Code) (rec : Lead.Record) (steps : Nat) : Bool :=
  let q := task rec (height rec.size)
  let b := prepared c true
  let f := prepared c false
  let hb := (ceilings b c.mask steps).read
  let hf := (ceilings f c.mask steps).read
  let best := propose c q b hb
  let mm := menus f c.mask hf
  (decide (q.mode≠1) || scan (estimate b hb best) never (136-c.rows)
    (Index.reverse 0) c.mask 0 0 0 0) &&
  test c q best b f hb hf mm 1 && test c q best b f hb hf mm 2

def valid (c : WholeGate.Code) (rec : Lead.Record) := auto c rec 4
end Seven.LongScan
