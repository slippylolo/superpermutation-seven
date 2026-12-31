import ReverseArm
import TileProof
namespace Seven.ReverseArm
open Tight EndCost EndNames Tile

theorem zer (v : Nat) : shift v 0 = v := by unfold shift; omega
theorem cyc (v : Nat) : shift v 6 = v := by unfold shift; omega
theorem inc (v k : Nat) : shift v (k+1) = Index.turn (shift v k) := by
  unfold shift Index.turn
  omega

def spin (s : Six) : Six := ⟨s.b,s.c,s.d,s.e,s.f,s.a⟩
def roll (s : Six) : Nat → Six
 | 0 => s
 | k+1 => spin (roll s k)

theorem spinning (v : Nat) : vector (Index.turn v) = spin (vector v) := by
 have h := cyc v
 simp only [inc,zer] at h
 simp only [vector,spin,h]

theorem rolling (v k : Nat) : vector (shift v k) = roll (vector v) k := by
 induction k with
 | zero => simp only [roll,zer]
 | succ k ih => rw [inc,spinning,roll,ih]

theorem prices (p : Memo Nat) (s : Six) (lo : 1 ≤ k) (hi : k ≤ 6) :
 due (amounts p (roll s k)) k = (amounts p s).read k := by
 have opts : k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
 rcases opts with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [due,roll,spin,amounts,Six.read] <;> omega

theorem cells (s : Six) (lo : 1 ≤ k) (hi : k ≤ 6) :
 covers (flip (tags (roll s k))) k i → covers (tags s) k i := by
 have opts : k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
 rcases opts with rfl | rfl | rfl | rfl | rfl | rfl <;>
   simp [covers,roll,spin,tags,flip] <;> grind

theorem cell (v : Nat) (lo : 1 ≤ k) (hi : k ≤ 6) :
 covers (Tight.read marks (shift v k)) k i → covers (Tight.read classes v) k i := by
 simp only [marks,classes,vectors,rd,build_eq,rolling]
 exact cells _ lo hi

theorem price (d : Code) (v : Nat) (lo : 1 ≤ k) (hi : k ≤ 6) :
 due (Tight.read (Tight.dues d) (shift v k)) k = (Tight.read (Tight.dues d) v).read k := by
 simp only [Tight.dues,vectors,rd,build_eq,rolling]
 exact prices _ _ lo hi

end Seven.ReverseArm
