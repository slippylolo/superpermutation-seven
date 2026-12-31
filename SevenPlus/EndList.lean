import SevenPlus.Rows
namespace Beginnings.Short

def five (xs : List Row) := (xs.filter fun r => r.2 == 5).length

def stops : Nat → State → List Row → Nat → List (List Row)
  | 0, _, _, _ => []
  | n+1, s, hist, f =>
    let cost := hist.length + s.heavy
    if 30 < cost ∨ s.score+4*(30-cost) < 38+f then [] else
    (if 38+f ≤ s.score then [hist.reverse] else []) ++
    if cost = 30 then [] else
      (children s).flatMap fun e =>
        stops n (advance s e.1 e.2) (e.2::hist) (f+(if e.2.2 = 5 then 1 else 0))

def candidates (depth : Nat) := stops depth root [fixed] 0
end Beginnings.Short
