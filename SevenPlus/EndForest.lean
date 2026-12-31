import SevenPlus.EndGate
import SevenPlus.EarlyEnd
namespace Beginnings.Short

def fan (m : Memory) : Nat → Nat → State → List Row → Nat → List (Task (List (List Row)))
  | 0, n, s, hist, f => [Task.spawn (fun _ => quick m n s hist f)]
  | _+1, 0, _, _, _ => []
  | k+1, n+1, s, hist, f =>
    let cost := hist.length + s.heavy
    if 30 < cost ∨ s.score+4*(30-cost) < 38+f then [] else
    (if 38+f ≤ s.score then [Task.pure [hist.reverse]] else []) ++
    if cost = 30 then [] else
      (nearChildren m s cost f).flatMap fun e =>
        fan m k n (progress m s e.1 e.2) (e.2::hist) (f+(if e.2.2 = 5 then 1 else 0))

theorem fan_eq (k n : Nat) (s : State) (hist : List Row) (f : Nat) :
    (fan m k n s hist f).flatMap Task.get=quick m n s hist f := by
  induction k generalizing n s hist f with
  | zero => simp [fan];rfl
  | succ k ih =>
    cases n with
    | zero => simp [fan,quick]
    | succ n =>
      rw [fan,quick]
      split
      · rfl
      rw [List.flatMap_append]
      split <;> split <;> simp [List.flatMap_assoc,ih]
end Beginnings.Short

namespace Seven.EndNames
open Beginnings.Short Beginnings.Tip210
def divided (depth : Nat) (ds : List Code) :=
  ((fan (make depth) 12 depth Beginnings.root [Beginnings.fixed] 0).flatMap Task.get).all
    (fun t => t == tip || ds.any fun d => fits d false [] t) &&
  ds.any (fun d => fits d true [] tip) &&
  labels.all (fun l => ds.any fun d => fits d false l.prior tip)

theorem divided_ok (depth : Nat) (ds : List Code) (h : divided depth ds = true) :
    cover depth ds = true := by
  simp only [divided,fan_eq,Bool.and_eq_true] at h
  simp only [cover,candidates,Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mpr ?_,h.1.2⟩,h.2⟩
  intro t ht
  exact List.all_eq_true.mp h.1.1 t (coversQuick _ _ _ _ ht)
end Seven.EndNames
