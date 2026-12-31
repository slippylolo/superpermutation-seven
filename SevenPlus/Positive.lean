import SevenPlus.SevenTree

namespace Seven
open ClassTree

theorem positive (a b : V) (ne : a ≠ b) : 0 < delta a b := by
  have ok : Fits a.val b.val (delta a b) := search_ok a.val b.val 6
  by_cases z : delta a b = 0
  · rw [z, fits_iff] at ok
    have keep : b.val.take 6 = b.val := List.take_of_length_le (by simp [b.property.1])
    simp only [Nat.sub_zero, List.drop_zero, keep] at ok
    exact False.elim (ne (Subtype.ext ok))
  · omega

theorem closePositive (w : List V) (h : simple cls w) (R : K → Prop)
    (shared : ∃ a, ∀ b, (R b ∧ hits cls w b) ↔ b = a)
    (fresh : ∃ b, hits cls w b ∧ ¬ R b) :
    path delta w + 1 ≤ tour delta w := by
  obtain ⟨a,one⟩ := shared
  obtain ⟨ha,mem⟩ := (one a).mpr rfl
  obtain ⟨b,hb,nb⟩ := fresh
  cases w with
  | nil => simp [hits] at hb
  | cons x xs =>
    cases xs with
    | nil => simp [hits] at mem hb; grind
    | cons y ys =>
      have nd := (List.nodup_cons.mp h).1
      have ne : finish y ys ≠ x := by
        intro same
        exact nd (List.mem_map.mpr ⟨_, finish_mem y ys, congrArg cls same⟩)
      have t := positive _ _ ne
      rw [tour, via_cost, links_cost, finish]
      omega
end Seven
