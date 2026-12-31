import SevenPlus.LongTask
namespace Seven.LongScan
open WholeGate

def swapScope (k : Nat) (D : Int) (n R : Nat) :=
  (k=1 ∧ 31≤D ∧ 164≤D+n ∧ n≤133 ∧ 34≤R) ∨
  (k=2 ∧ 28≤D ∧ n≤132 ∧ (D=28 → n=104 ∨ n=108 ∨ n=112 ∨ n=116) ∧
   (D<31 → 131≤D+n) ∧ (29≤D → 34≤R))

instance (k D n R) : Decidable (swapScope k D n R) := by unfold swapScope;infer_instance

def swing (one two : Int) (D : Int) (R : Nat) :=
  if 31≤D ∧ 34≤R then min one two else two

def swapStop (c : Code) (q : Task) (one two D : Int) (R : Nat) : Check :=
  fun _ s x n low =>
    decide (n<29 ∨ (q.mode=3 ∧ 2*c.rows<n+q.pos ∧ -(q.crest:Int)<low) ∨
      ((s<one ∨ ¬swapScope 1 (D+x) n R) ∧ (s<two ∨ ¬swapScope 2 (D+x) n R)))

def swapNext (c : Code) (q : Task) (one two best : Int) (b : Fast.Table) (hb : Nat → Int) : Check :=
  fun used s D n _ =>
    let g := swing one two D n
    decide (n<21 ∨ D<28 ∨ 133<n ∨ s+best<g) ||
    scan (leftRule b hb q 2 g) (swapStop c q one two D n) (133-n) (Index.reverse 0) used s 0 n 0

def swapRun (c : Code) (q : Task) (best : Int)
    (b f : Fast.Table) (hb hf : Nat → Int) (mm : Memo (List Move)) (one two : Int) :=
  let st := swapNext c q one two best b hb
  if q.mode=1 then
    let a : Rule := ⟨f,hf,min one two-best,false,0⟩
    search a mm st (133-c.rows) q.last c.mask 0 q.drift c.rows 0
  else st c.mask 0 q.drift c.rows 0

def swapGate (c : Code) (q : Task) (best0 : Option Nat) (steps : Nat) (one two : Int) :=
  let b := prepared c true
  let hb := (ceilings b c.mask steps).read
  if q.mode=1 then
    let best := match best0 with | some t => (t:Int) | none => propose c q b hb
    (decide ((c.cap:Int) ≤ best) || scan (estimate b hb best) never (133-c.rows)
      (Index.reverse 0) c.mask 0 0 0 0) &&
    let f := prepared c false
    let hf := (ceilings f c.mask steps).read
    swapRun c q best b f hb hf (menus f c.mask hf) one two
  else swapNext c q one two c.cap b hb c.mask 0 q.drift c.rows 0

def swapValid (c : Code) (rec : Lead.Record) (debt : Nat) (best0 : Option Nat) (steps : Nat) :=
  let one := target c 1 - debt
  let two := target c 2 - debt
  decide (2*(c.cap:Int) < min one two ∨
    (rec.mode≠1 ∧ (rec.drift<28 ∨ (c.cap:Int)<swing one two rec.drift rec.size))) ||
    swapGate c (task rec (height rec.size)) best0 steps one two
end Seven.LongScan
