import SevenPlus.Rise
namespace Seven.Reflection
open Prefix

private theorem skipToll (k : Nat) (vs us : List Int)
    (s : us.IsSuffix (List.replicate k (-26) ++ vs)) :
    ∃ h : List Int, h.IsSuffix vs ∧ us.sum ≤ h.sum := by
  induction k with
  | zero => exact ⟨us,s,Int.le_refl _⟩
  | succ k ih =>
    obtain ⟨l,eq⟩ := s
    cases l with
    | nil =>
      have same : us = List.replicate (k+1) (-26) ++ vs := eq
      refine ⟨vs,by simp,?_⟩
      simp [same]; omega
    | cons x xs =>
      apply ih
      exact ⟨xs,by simpa [List.replicate_succ] using congrArg List.tail eq⟩

theorem tickSuffix (rs : List Row) (us : List Int) (h : us.IsSuffix (ticks rs)) :
    us.sum ≤ score (terminal rs) := by
  induction rs generalizing us with
  | nil => simp [ticks] at h; simp [h,terminal,score,states,units,heavies]
  | cons r rs ih =>
    obtain ⟨l,eq⟩ := h
    cases l with
    | nil =>
      have t : us = ticks (r::rs) := eq
      rw [t,ticks_score]; exact bestScore _
    | cons x xs =>
      have lt := (lastMinimum (r::rs) (terminal rs)
        ((suffix rs).trans ⟨[r],rfl⟩)).1
      cases rs with
      | nil =>
        have : us = [] := by simp [ticks] at eq; grind
        rw [this]; exact lt
      | cons t ts =>
        have y := congrArg List.tail eq
        obtain ⟨a,sa,le⟩ := skipToll (seam r t-2) (ticks (t::ts)) us
          ⟨xs,by simpa [ticks,toll] using y⟩
        have := ih a sa; omega

theorem backwardsNonpos (rs b : List Row) (split : rs = b ++ terminal rs)
    (u : List Int) (pre : u.IsPrefix (charged b (terminal rs)).reverse) :
    u.sum ≤ 0 := by
  obtain ⟨z,eq⟩ := pre
  have e : z.reverse ++ u.reverse = charged b (terminal rs) := by
    simpa using congrArg List.reverse eq
  have full := ticks_append b (terminal rs)
  rw [←split,←e,List.append_assoc] at full
  have h := tickSuffix rs (u.reverse ++ ticks (terminal rs)) ⟨z.reverse,full.symm⟩
  rw [List.sum_append,sumRev,ticks_score] at h
  omega
end Seven.Reflection
