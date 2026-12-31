import ReverseMenu
import ReverseClean
namespace Seven.ReverseArm
set_option maxRecDepth 512
open Tile DTable Tight EndCost EndNames

theorem due_le (d : Code) (v j a : Nat) (lo : 1 ≤ j) (hi : a ≤ 6) (h : j≤a) :
 due (Tight.read (Tight.dues d) v) j ≤ due (Tight.read (Tight.dues d) v) a := by
 by_cases full : a=6
 · simp only [due,full,↓reduceIte]
   split <;> omega
 have n : j≠6 := by omega
 have eq : (Tight.read (Tight.dues d) v).read (6-a) = Tile.value d v (6-a) := Tight.dues_eq d v (6-a) (by omega) (by omega)
 have w := Tile.pay_le d v (6-a) (6-j) (by omega) (by omega) (by omega)
 rw [←eq] at w
 simp only [cash,ite_eq_right (show 6-j≠0 by omega)] at w
 simp only [due,n,full,↓reduceIte]
 omega

theorem vacancy (u : Board) (h : Inside u m) (low : 1 ≤ k) (hi : k ≤ 6)
    (dis : m &&& rawMask v (reserve k)=0) : k ≤ allowed u (Tight.read marks (shift v k)) := by
  apply fits _ _ _ hi
  intro i a
  have hit := hit_bit v k i low hi (cell v low hi a)
  have x := congrArg (fun m : Nat => m.testBit i.val) dis
  cases e : u[i.val]
  · rfl
  · have g := h i e
    simp [Nat.testBit_and,hit,g] at x
theorem run (c : ReverseArm.Clean go) (g : Group) (hi : k ≤ 6)
    (yes : ok (ReverseArm.down go p g s k (change w g.cls k true))) (pos : 1 ≤ j) (low : j≤k)
    (earn : ∀ a, j ≤ a → a ≤ 6 → s ≤ due p a) :
    ∃ q, Held q w g.cls j ∧ ok (go (g.pick.read j) j (due p j) q) :=
  ReverseArm.played c (Tile.marked w g.cls k hi) hi yes pos low earn

theorem apply_menu {high : Nat} (hu : Inside u m) (c : ReverseArm.Clean go)
    (test : ok (ReverseArm.scan (book d) go u high s (Tight.read (ReverseArm.choices b) v)))
    (hit : r ∈ Tight.read (catalog false b) v) (wide : r.width≤high)
    (dis : m &&& r.mask = 0) (enough : s≤(Tight.read (Tight.dues d) r.idx).read r.width) :
    ∃ x, Inside x (m ||| r.mask) ∧
      ok (go r.next r.width ((Tight.read (Tight.dues d) r.idx).read r.width) x) := by
  obtain ⟨lo,hi,mask,xn⟩ := move hit
  obtain ⟨width,hz,jw⟩ := chosen hit
  unfold pivot at hz xn
  rw [mask] at dis
  have eq : due (Tight.read (Tight.dues d) (shift r.idx r.width)) r.width =
    (Tight.read (Tight.dues d) r.idx).read r.width := price d r.idx lo hi
  have earn (a : Nat) (big : r.width ≤ a) (small : a ≤ 6) : s ≤ due (Tight.read (Tight.dues d) (shift r.idx r.width)) a := by
    rw [←eq] at enough
    exact Nat.le_trans enough (due_le d _ _ _ lo small big)
  obtain ⟨w,sub,here⟩ := ReverseArm.selected c test hz
  have local' := sub.inside hu
  have up : (min high (min width (allowed w (Tight.read marks (shift r.idx r.width)))))≤6 := by
    have := allowed_le w (Tight.read marks (shift r.idx r.width))
    omega
  have there : r.width≤(min high (min width (allowed w (Tight.read marks (shift r.idx r.width))))) :=
    Nat.le_min.mpr ⟨wide,Nat.le_min.mpr ⟨jw,vacancy _ local' lo hi dis⟩⟩
  simp only [ReverseArm.Checked,book,ReverseArm.group,Tile.price] at here
  have earn6 := earn 6 hi (Nat.le_refl _)
  simp only [due,↓reduceIte] at earn6
  have accept := here earn6 (by omega) (earn _ there up)
  generalize hc : Tight.read marks (shift r.idx r.width) = cs at up there accept
  obtain ⟨z,held,valid⟩ := ReverseArm.run c ⟨shift r.idx r.width,width,cs,Tight.read picks (shift r.idx r.width)⟩ up accept lo there earn
  change Held z w cs r.width at held
  rw [←hc] at held
  have old : Held z w (Tight.read classes r.idx) r.width :=
     fun i h => (held i h).imp_right (cell _ lo hi)
  dsimp only at valid
  rw [eq,xn] at valid
  rw [mask]
  exact ⟨z,old.inside local' lo hi,valid⟩
end Seven.ReverseArm
