import SevenPlus.GuardRules
namespace Beginnings

def possible (extra : Bool) : Nat → Nat → State → List Row → Bool
  | 0, _, _, _ => true
  | n+1, size, s, hist =>
    if extra && (size == 20 || size == 21 || size == 23 || size == 26) &&
       !(guard hist.reverse) then false
    else if 31 ≤ size+s.heavy ∧ 38 ≤ s.score then true
    else (children s).any fun e =>
      possible extra n (size+1) (advance s e.1 e.2) (e.2::hist)

structure Result where
  pos : Nat
  count : Nat
  passed : Bool
deriving Repr, BEq, DecidableEq

abbrev Choice := Nat → Bool
abbrev Frame := List Row × State

def inspect (keep extra : Choice) (a : Result) (f : Frame) : Result :=
  if keep a.pos then ⟨a.pos+1, a.count+1, a.passed⟩
  else ⟨a.pos+1, a.count, a.passed && !(possible (extra a.pos) 117 20 f.2 f.1)⟩

def sweep (keep extra : Choice) : Nat → State → List Row → Result → Result
  | 0, s, hist, a => inspect keep extra a (hist, s)
  | k+1, s, hist, a =>
    (children s).foldl (fun v e =>
      sweep keep extra k (advance s e.1 e.2) (e.2::hist) v) a

def survey (keep extra : Choice) :=
  sweep keep extra 19 root [fixed] ⟨0,0,true⟩

end Beginnings
