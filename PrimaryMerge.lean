import PrimaryGroup

namespace Seven.Forest.Primary

def Witness (n : Nat) := ∃ d : EndNames.Code, d.label=rows n ∧ probe d=true

def Ready (lo hi : Nat) := ∀ n, lo ≤ n → n < hi → Witness n

theorem joinReady (a : Ready lo mid) (b : Ready mid hi) : Ready lo hi := by
  intro n l r
  by_cases e : n < mid
  · exact a n l e
  · exact b n (by omega) r

theorem sectionReady (h : play body lo hi=true) : Ready lo hi := by
  intro n lower upper
  have ok := play_ok (j := n-lo) h (by omega)
  refine ⟨_,?_,ok⟩
  change rows (lo+(n-lo)) = rows n
  rw [Nat.add_sub_of_le lower]

theorem groupReady (h : grouped pages lo hi=true) : Ready lo hi := by
  induction pages generalizing lo with
  | nil =>
    have eq : lo=hi := beq_iff_eq.mp h
    intro n l r
    omega
  | cons body bs ih =>
    have both := Bool.and_eq_true_iff.mp h
    exact joinReady (sectionReady both.1) (ih both.2)

end Seven.Forest.Primary
