import TileMask

namespace Seven.Tile
open EndCost EndNames Tight

def Below (u w : Board) := ∀ i : Id, u[i.val]=true → w[i.val]=true
def Held (u w : Board) (c : Tags) (k : Nat) :=
  ∀ i : Id, u[i.val]=true → w[i.val]=true ∨ covers c k i

theorem Below.inside (h : Below u w) (g : Inside w m) : Inside u m :=
  fun i a=>g i (h i a)

theorem Below.trans (h : Below u v) (g : Below v w) : Below u w :=
  fun i a=>g i (h i a)

theorem Below.held (h : Below u v) (g : Held v w c k) : Held u w c k :=
  fun i a=>g i (h i a)

theorem Held.inside (h : Held u w (Tight.read classes v) k)
    (m : Inside w s) (lo : 1 ≤ k) (hi : k ≤ 6) : Inside u (s ||| rawMask v (reserve k)) := by
  intro i a
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact (h i a).imp (m i) (hit_bit v k i lo hi)

theorem Held.zero (h : Held u w c 0) : Below u w := by
  intro i a
  simpa [covers] using h i a

theorem marked (u : Board) (c : Tags) (k : Nat) (hi : k ≤ 6) :
    Held (change u c k true) u c k := by
  intro i a
  have cases' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [change,covers,Vector.getElem_set] at a ⊢ <;> grind

theorem Held.clear (h : Held u w c k) (hi : k ≤ 6) :
    Below (change u c k false) w := by
  intro i a
  have g := h i
  have cases' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [change,covers,Vector.getElem_set] at a g <;> grind

theorem Held.shrunk (h : Held u w c (k+1)) (hi : k < 6) :
    Held (shrink u c (k+1)) w c k := by
  intro i a
  have g := h i
  have cases' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [shrink,covers,Vector.getElem_set] at a g ⊢ <;> grind

end Seven.Tile
