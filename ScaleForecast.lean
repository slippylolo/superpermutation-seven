import ScaleTerms

namespace Seven.Scale
open Reflection Prefix

def estimate (n : Nat) (s : Int) :=
  137 - (n:Int) - min 72 (min (137 - (n:Int)) (s-38))

def forecast (n : Nat) (s : Int) : Int :=
  let gap := (n:Int) - estimate n s
  if gap < 0 ∨ Q gap.toNat < s then 1 else 0

theorem forecast_ok (t : List Row) :
    forecast (units t) (score t) = (prediction t : Int) := by
  have eq : estimate (units t) (score t) = beforeLower t := rfl
  unfold forecast prediction
  rw [eq]
  let gap := (units t:Int) - beforeLower t
  have h := minCost_spec (score t)
  by_cases big : beforeLower t + (minCost (score t) : Int) > (units t:Int)
  · have h' : gap < 0 ∨ Q gap.toNat < score t := by
      by_cases neg : gap < 0
      · exact .inl neg
      · right
        apply Int.lt_of_not_ge
        intro pass
        have less := h.2 _ pass
        omega
    dsimp [gap] at h'
    simp only [h',big,↓reduceIte,Int.ofNat_one]
  · have m : minCost (score t) ≤ gap.toNat := by omega
    have cap := Q_mono m
    have h' : ¬ (gap < 0 ∨ Q gap.toNat < score t) := by have := h.1;omega
    dsimp [gap] at h'
    simp only [h',big,↓reduceIte,Int.ofNat_zero]

def due (r : Rate) (n : Nat) (s : Int) :=
  r.discount (35 - ((s+n)/5)) (forecast n s) (estimate n s)

theorem due_ok (r : Rate) (t : List Row) :
    due r (units t) (score t) = r.discount (35-endGain t) (prediction t) (beforeLower t) := by
  have g : (score t + (units t:Int))/5 = endGain t := by unfold score endGain;omega
  simp only [due,g,forecast_ok,estimate,beforeLower,slack]
end Seven.Scale
