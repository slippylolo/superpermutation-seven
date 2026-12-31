import SevenPlus.WholeLink
import SevenPlus.WholePrice
import SevenPlus.Required
namespace Seven.WholeGate
open ClassTree Required Cuts Cuts.Early

def candidate (s : Shape) (t : Nat) (b : Int) (flag : Bool) : Prop :=
  let g : Int := if s.pieces = 1 then max 3 (s.score:Int) else 3
  if flag then
    4 ≤ t ∧ b ≤ (s.score:Int) + ((t:Int)-s.pieces)*g-3 ∧
      (t=4 → s.pieces=2 ∨ 21 ≤ s.rows)
  else
    s.pieces < t ∧ b ≤ (s.score:Int) + ((t:Int)-s.pieces-1)*g-3

private theorem Code.beats (c : Code) (flag : Bool) (t : Nat) (s : Shape) (b : Int)
    (ok : c.valid) (hit : suits s c flag) (branch : candidate s t b flag)
    (low : 0 ≤ b) (small : t ≤ 137) : c.strict c.total t b := by
  have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 t (List.mem_range.mpr (by omega))
  unfold Code.scoreTest at a
  have h := of_decide_eq_true a
  have bmax : b ≤ c.bound t flag ∧ c.strict c.total t (c.bound t flag) := by
    obtain ⟨e,r,z,tag⟩ := hit
    simp only [candidate,e,r,z] at branch
    cases flag
    · have more : b ≤ c.bound t false := branch.2
      exact ⟨more,h.1 tag branch.1 (by omega)⟩
    · have more : b ≤ c.bound t true := by simpa [Code.bound,Code.grade] using branch.2.1
      exact ⟨more,h.2 tag branch.1 branch.2.2 (by omega)⟩
  have := Int.mul_le_mul_of_nonneg_right bmax.1 (show (0:Int) ≤ c.excess by omega)
  unfold Code.strict at *
  omega

theorem supply (ok : ready book) (cov : matched book pick)
    (s : Shape) (mem : s ∈ singles ++ pairs) (P : Rename.Perm) (fix : Strings)
    (anchor : ∀ c, s.mask.testBit (Index.cId c) = true ↔
        hits cls (fix.flatten.map (Rename.state P)) c)
    (rows : (s.rows : Int) = total openCost fix) (number : s.pieces = fix.length)
    (branch : candidate s t b flag) (low : 0 ≤ b) (small : t ≤ 137) :
    Whole.excludes fix t b 136 := by
  obtain ⟨c,p,hit,check,cap,full,z,cheap,pure⟩ := deliver ok cov s mem P _ anchor flag
  have strict := c.beats flag t s b check hit branch low small
  refine ⟨p,c.unit,c.cap,c.excess,⟨by omega,by omega,by omega,z,cheap,pure⟩,?_⟩
  rw [Whole.lhs,←number,←rows,full,hit.1,hit.2.1]
  exact strict

end Seven.WholeGate
