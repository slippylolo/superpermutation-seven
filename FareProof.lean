import Fare
import TreeSpeedProof
import PatronProof

namespace Seven.Forest.Fare
open Reflection EndNames

theorem sponsorPaid (s : Sponsor) (yes : s.tested=true) (front : Speed.donate s.d s.t rs=true) :
    PaysSmall ⟨rs,.whole⟩ := by
  rw [s.result,s.calendar] at yes
  rw [s.calendar] at front
  simp only [Speed.eligible,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨ne,eco⟩,cy⟩,gen⟩,bw⟩ := yes
  exact Patron.paid (longIfSplit EndNames.excluded) _ s.d ne eco
    (RapidCycles.cached_ok _ _ cy) (Speed.generic_ok s.d gen)
    (Speed.back_ok s.d bw) (Speed.donate_ok s.d rs front)

theorem inherit_ok (ok : inherit xs k rs=true) : PaysSmall ⟨rs,.whole⟩ := by
  unfold inherit at ok
  split at ok
  · exact sponsorPaid _ (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2
  · contradiction

theorem rightLabel (b : Batch) (j : Nat) (rs : Pattern) :
    (propose b j rs).label = rs := by
  unfold propose
  dsimp only
  split
  · rfl
  · rfl

theorem issued (b : Batch) (j : Nat) (rs : Pattern) :
    Bill.field (propose b j rs) := by
  unfold propose
  dsimp only
  split
  · exact Bill.issue_field rs 0 #[]
  · exact Bill.issue_field rs 0 #[]

theorem reader_ok (b : Batch) (paid : Page.sound special) : validHit (reader special) b := by
  intro j rs test
  simp only [reader,hit] at test
  split at test
  · exact paid rs (of_decide_eq_true test)
  split at test
  · exact inherit_ok test
  · simpa only [rightLabel] using Speed.quickAccepted b.packet.cache _ (issued b j rs) test

section
open Beginnings Scopes
variable (d : Reader Batch) (p : Batch)
theorem leaves_ok (n : Nat) (t : Tree) (h : List Row) (size j k : Nat)
    (ok : leaves d p n t h size j = some k) (m : a ∈ tasks n t h) (whole : a.kind=.whole) :
    ∃ u : List Row, u.IsPrefix a.rows ∧ (d.fallback a.rows=true ∨ ∃ i, d.hit p i u=true) := by
  induction n generalizing t h size j k with
  | zero => simp [tasks] at m
  | succ n ih =>
    by_cases pass : reached d p h size j = true
    · exact ⟨h.reverse,initial _ _ _ m,.inr ⟨j,(Bool.and_eq_true_iff.mp pass).2⟩⟩
    cases t with
    | forbid => simp [tasks] at m
    | both => simp [tasks] at m; rcases m with rfl | rfl <;> contradiction
    | whole =>
      have yes : d.fallback h.reverse=true := by
        apply Classical.byContradiction; intro no
        simp [leaves,pass,no] at ok
      simp [tasks] at m; subst a
      exact ⟨h.reverse,by simp,.inl yes⟩
    | split stop xs =>
      simp only [leaves] at ok
      rcases List.mem_append.mp m with first | later
      · cases stop <;> simp_all
      obtain ⟨e,mem,ma⟩ := List.mem_flatMap.mp later
      obtain ⟨i,z,hz⟩ := fed _ xs j k ok mem
      exact ih _ _ _ _ _ hz ma

end

theorem complete (paid : Page.sound special) (ok : check generate special lo hi data code=true) :
    Primary.Residue lo hi := by
  intro i a b keep other x m _ kind
  have mem : i ∈ List.range' lo (hi-lo) := List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩
  obtain ⟨j,k,h⟩ := fed _ _ 0 _ (beq_iff_eq.mp ok) mem
  simp only [one,other,keep,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨u,pre,bad | ⟨idx,yes⟩⟩ := leaves_ok (reader special) _ _ _ _ _ _ k h m kind
  · cases bad
  · exact Trunk.sub _ x (reader_ok _ paid _ _ yes) rfl pre
end Seven.Forest.Fare
