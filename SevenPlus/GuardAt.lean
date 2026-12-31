import SevenPlus.GuardRules
namespace Beginnings

private def endAt (pre : List Row) (a : Word) : List Row → Nat → Bool
  | [], _ => true
  | r::rs, 0 => boundary pre a (finalVisit r) rs
  | _::rs, j+1 => endAt pre a rs j

private def startAt (pre : List Row) : List Row → Nat → Nat → Bool
  | [], _, _ => true
  | r::rs, 0, j => endAt pre r.1 (r::rs) j
  | r::rs, i+1, j => startAt (r::pre) rs i j

def guardAt (ts : List Row) (i j : Nat) : Bool :=
  if i ≤ j then startAt [] ts i (j-i) else true

private theorem endOK (pre : List Row) (a : Word) (rs : List Row)
    (h : ends pre a rs = true) (j : Nat) : endAt pre a rs j = true := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih =>
    simp only [ends,Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j => exact ih h.2 j

private theorem startOK (pre ts : List Row) (h : starts pre ts = true)
    (i j : Nat) : startAt pre ts i j = true := by
  induction ts generalizing pre i with
  | nil => rfl
  | cons r rs ih =>
    simp only [starts,Bool.and_eq_true] at h
    cases i with
    | zero => exact endOK _ _ _ h.1 j
    | succ i => exact ih _ h.2 i

theorem guard_at (h : guard ts = true) (i j : Nat) : guardAt ts i j = true := by
  unfold guardAt
  split
  · exact startOK [] ts h i (j-i)
  · rfl

end Beginnings
