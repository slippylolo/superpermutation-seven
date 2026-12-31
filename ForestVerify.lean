import ForestMotion
import SevenPlus.PriceTree

namespace Beginnings.ForestMasks
open Scopes

def cold (extra : Bool) : Nat → Nat → Point → List Row → Bool
  | 0,_,_,_ => false
  | n+1,size,s,h =>
    if extra && (size == 20 || size == 21 || size == 23 || size == 26) &&
       !(guard h.reverse) then true
    else if 31 ≤ size+s.heavy ∧ 38 ≤ s.score then false
    else go s fun r t => cold extra n (size+1) t (r::h)

theorem cold_ok (extra : Bool) (n size : Nat) (s : State) (h : List Row)
    (safe : Safe seen s) (ok : cold extra n size (point s seen) h=true) :
    possible extra n size s h=false := by
  induction n generalizing size s h seen with
  | zero => contradiction
  | succ n ih =>
    rw [cold] at ok
    rw [possible]
    split
    · rfl
    · rename_i e
      rw [ite_eq_right e] at ok
      split
      · rename_i f
        have eq : 31 ≤ size+(point s seen).heavy ∧ 38 ≤ (point s seen).score := f
        rw [ite_eq_left eq] at ok
        contradiction
      · rename_i f
        have eq : ¬(31 ≤ size+(point s seen).heavy ∧ 38 ≤ (point s seen).score) := f
        rw [ite_eq_right eq] at ok
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨u,m,b⟩ := List.any_eq_true.mp yes
        have no := ih _ _ _ (advanced safe u) (go_ok safe ok m)
        simp [no] at b

def hot : Nat → Tree → Point → Nat → Nat → List Row → Bool
  | 0,_,_,_,_,_ => false
  | _+1,.whole,_,_,_,_ => true
  | _+1,.both,_,_,_,_ => true
  | _+1,.forbid i j,_,_,_,h => !(guardAt h.reverse i j)
  | n+1,.split stop todo,s,size,f,h =>
    if stop = false ∧ 31 ≤ size+s.heavy ∧ 38+f ≤ s.score then
      !(guard h.reverse)
    else go s fun r t => hot n (nextNode r todo) t (size+1) (f+(if r.2=5 then 1 else 0)) (r::h)

theorem hot_ok (n : Nat) (t : Tree) (s : State) (size f : Nat) (h : List Row)
    (safe : Safe seen s) (ok : hot n t (point s seen) size f h=true) :
    check n t s size f h=true := by
  induction n generalizing t size f s h seen with
  | zero => contradiction
  | succ n ih =>
    cases t with
    | whole => rfl
    | both => rfl
    | forbid => exact ok
    | split stop todo =>
      rw [hot] at ok
      rw [check]
      split
      · rename_i a
        have yes : stop = false ∧ 31 ≤ size+(point s seen).heavy ∧ 38+f ≤ (point s seen).score := a
        rw [ite_eq_left yes] at ok
        exact ok
      · rename_i a
        have no : ¬(stop = false ∧ 31 ≤ size+(point s seen).heavy ∧
            38+f ≤ (point s seen).score) := a
        rw [ite_eq_right no] at ok
        apply List.all_eq_true.mpr
        intro e m
        exact ih _ _ _ _ _ (advanced safe e) (go_ok safe ok m)
end Beginnings.ForestMasks
