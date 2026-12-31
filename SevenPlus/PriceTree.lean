import SevenPlus.Survey
import SevenPlus.GuardAt
namespace Beginnings.Scopes

inductive Tree where
  | whole
  | both
  | forbid (i j : Nat)
  | split (stop : Bool) (branches : List (Row × Tree))

def nextNode (r : Row) : List (Row × Tree) → Tree
  | [] => .split false []
  | (u,t)::xs => if u = r then t else nextNode r xs

def fiveCount (xs : List Row) := (xs.filter fun r => r.2 == 5).length

def check : Nat → Tree → State → Nat → Nat → List Row → Bool
  | 0, _, _, _, _, _ => false
  | _+1, .whole, _, _, _, _ => true
  | _+1, .both, _, _, _, _ => true
  | _+1, .forbid i j, _, _, _, hist => !(guardAt hist.reverse i j)
  | n+1, .split stop todo, s, size, f, hist =>
    if stop = false ∧ 31 ≤ size+s.heavy ∧ 38+f ≤ s.score then
      !(guard hist.reverse)
    else (children s).all fun e =>
      check n (nextNode e.2 todo) (advance s e.1 e.2)
        (size+1) (f+(if e.2.2 = 5 then 1 else 0)) (e.2::hist)

def count : Nat → Tree → Nat
  | 0, _ => 0
  | _+1, .whole => 1
  | _+1, .both => 2
  | _+1, .forbid .. => 0
  | n+1, .split stop xs =>
    (if stop then 1 else 0) + (xs.map fun e => count n e.2).sum

inductive Kind where
  | whole
  | stop
  | extend

structure Scope where
  rows : List Row
  kind : Kind

def Scope.applies (a : Scope) (t : List Row) : Prop :=
  a.rows.IsPrefix t ∧ match a.kind with
    | .whole => True
    | .stop => a.rows = t
    | .extend => a.rows.length < t.length

def tasks : Nat → Tree → List Row → List Scope
  | 0, _, _ => []
  | _+1, .whole, h => [⟨h.reverse,.whole⟩]
  | _+1, .both, h => [⟨h.reverse,.stop⟩,⟨h.reverse,.extend⟩]
  | _+1, .forbid .., _ => []
  | n+1, .split stop xs, h =>
    (if stop then [⟨h.reverse,.stop⟩] else []) ++
      xs.flatMap (fun e => tasks n e.2 (e.1::h))

abbrev Program := Nat → Word → Tree

def work (keep : Choice) (job : Program) (v : Result) (f : Frame) : Result :=
  if keep v.pos then
    let t := job v.pos f.2.last
    ⟨v.pos+1,v.count+count 120 t,
     v.passed && check 120 t f.2 20 (fiveCount f.1) f.1⟩
  else ⟨v.pos+1,v.count,v.passed⟩

def review (keep : Choice) (job : Program) : Nat → State → List Row → Result → Result
  | 0, s, h, v => work keep job v (h,s)
  | n+1, s, h, v =>
    (children s).foldl (fun a e =>
      review keep job n (advance s e.1 e.2) (e.2::h) a) v

def report (keep : Choice) (job : Program) :=
  review keep job 19 root [fixed] ⟨0,0,true⟩

end Beginnings.Scopes
