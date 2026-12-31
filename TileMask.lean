import Tile
import Shapes
namespace Seven.Tile
open EndCost EndNames Tight

def covers (c : Tags) (k : Nat) (i : Id) : Prop :=
  (1 ≤ k ∧ i.val=c.a.val) ∨ (2 ≤ k ∧ i.val=c.b.val) ∨
  (3 ≤ k ∧ i.val=c.c.val) ∨ (4 ≤ k ∧ i.val=c.d.val) ∨
  (5 ≤ k ∧ (i.val=c.e.val ∨ i.val=c.f.val))

def Inside (u : Board) (m : Nat) := ∀ i : Id, u[i.val]=true → m.testBit i.val=true

theorem start_safe (d : Code) : Inside (start d) (Tight.fixed d.label) := by
  intro i a
  simp only [start,Vector.getElem_ofFn,Bool.and_eq_true] at a
  exact a.2

theorem tag_cl (v : Nat) : (tag (LongScan.cls false v)).val = LongScan.cls false v := by
  have small : LongScan.cls false v < 1025 := by
    unfold LongScan.cls Index.cls
    exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  simp [tag,small]

theorem hit_bit (v k : Nat) (i : Id) (low : 1 ≤ k) (hi : k ≤ 6)
    (hit : covers (Tight.read classes v) k i) :
    (rawMask v (reserve k)).testBit i.val = true := by
  simp only [covers,Tight.rd,classes,build_eq,tags,vectors,vector,
    LongScan.forwardClasses,LongScan.cache_eq,tag_cl] at hit
  have ax : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases ax with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rawMask,Sole.read_eq,raw,reserve,Fast.reference,Nat.testBit_or,
      Fast.bit_at,Fast.tag] <;> omega

theorem fits (u : Board) (c : Tags) (h : ∀ i, covers c k i → u[i.val]=false)
    (hi : k ≤ 6) : k ≤ allowed u c := by
  have a := h c.a
  have b := h c.b
  have x := h c.c
  have d := h c.d
  have e := h c.e
  have f := h c.f
  simp only [covers] at a b x d e f
  unfold allowed
  grind

theorem free (u : Board) (h : Inside u m) (low : 1 ≤ k) (hi : k ≤ 6)
    (dis : m &&& rawMask v (reserve k)=0) : k ≤ allowed u (Tight.read classes v) := by
  apply fits _ _ _ hi
  intro i a
  have hit := hit_bit v k i low hi a
  have x := congrArg (fun m : Nat => m.testBit i.val) dis
  cases e : u[i.val]
  · rfl
  · have g := h i e
    simp [Nat.testBit_and,hit,g] at x

end Seven.Tile
