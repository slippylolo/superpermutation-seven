import PaceNum
import TileProof
namespace Seven.Pace
open EndNames Tight

def Sim (go : Go) (slow : Tile.Go) :=
  ∀ v u s, s ≤ 100000 → Tile.ok (go v u (small s)) → go v u (small s)=slow v u s

theorem get_load (p : Six) (m k : Nat) (hi : k≤6) :
    (load p m).get k = small (Tile.cash p k) := by
  have cases' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem simulation (sim : Sim go slow) (hu : U≤100000) (hm : M≤100000) (hs : s≤100000)
    (hi : k≤6) (ok : Tile.ok (down (small U) (small M) go (load p m) g (small s) k u)) :
    down (small U) (small M) go (load p m) g (small s) k u =
      Tile.down U M slow p g s k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have here := get_load p m (k+1) hi
    simp only [Tile.cash,Nat.succ_ne_zero,↓reduceIte] at here
    let y := p.read (k+1)
    have e : (load p m).get (k+1)=small y := here
    by_cases lo : small s+small y ≤ small U
    · have low : s+y ≤ U := (below _ _ _ hs hu).mp lo
      rw [down,e,ite_eq_left lo,Tile.down,ite_eq_left low]
    have low : ¬s+y ≤ U := fun a=>lo ((below _ _ _ hs hu).mpr a)
    have up : small s+small y-small U ≤ small M := by
      by_cases h : small s+small y-small U > small M
      · rw [down,e,ite_eq_right lo,ite_eq_left h] at ok
        simp [Tile.ok] at ok
      · simpa using h
    obtain ⟨cap,eq⟩ := debit _ _ _ _ hs hu hm lo up
    have u1 : ¬small s+small y-small U > small M := by simpa using up
    have u2 : ¬s+y-U > M := by omega
    let z := go (g.pick.read (k+1)) u (small (s+y-U))
    have step : down (small U) (small M) go (load p m) g (small s) (k+1) u =
      (if z[1024] then z else down (small U) (small M) go (load p m) g (small s)
       k (Tile.shrink z g.cls (k+1))) := by
      rw [down,e,ite_eq_right lo,ite_eq_right u1,eq]
    rw [step] at ok ⊢
    cases hz : z[1024]
    · have alt : z = slow (g.pick.read (k+1)) u (s+y-U) := sim _ _ _ (Nat.le_trans cap hm) hz
      rw [Tile.down,ite_eq_right low,ite_eq_right u2,←alt]
      simp only [hz,Bool.false_eq_true,↓reduceIte] at ok ⊢
      exact ih (by omega) ok
    · simp [hz,Tile.ok] at ok
end Seven.Pace
