import Turbo
import TurboMask

namespace Seven.Turbo
open Tight
def ok (u : Board) := u[1024] = false
theorem bad (u : Board) : ¬ok (u.set 1024 true) := by
  unfold ok
  rw [←look,mark]
  simp

def Sim (m : Nat) (go : Go) (slow : Tile.Go) :=
  ∀ v u s, s ≤ m → ok (go (route v) u (small s)) →
    shadow (go (route v) u (small s)) = slow v (shadow u) s

def spec (unit cap : UInt32) (go : Go) (p : Pace.Rates) (g : Tile.Group) (s : UInt32) : Nat → Board → Board
 | 0,u => u
 | k+1,u =>
    let y := s+p.get (k+1)
    if y ≤ unit then change u g.cls (k+1) false else
    if y-unit > cap then u.set 1024 true else
    let z := go (route (g.pick.read (k+1))) u (y-unit)
    if z[1024] then z else spec unit cap go p g s k (shrink z g.cls (k+1))

theorem restored (p : Six) (g : Tile.Group) (m : Nat) :
    (load g.cls (exits g.pick) p m).cls=g.cls := by
  simp only [load,Rates.cls,rebake]

theorem down_eq (g : Tile.Group) (hi : k≤6) :
    down a b go (load g.cls (exits g.pick) p m) s k u =
    spec a b go (Pace.load p m) g s k u := by
  have hq : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [down, Nat.reduceEqDiff,↓reduceIte,down6,down5,down4,down3,down2,down1,restored] <;> rfl

theorem simulation (sim : Sim M go slow) (hu : U≤100000) (hm : M≤100000) (hs : s≤100000)
    (hi : k≤6) (ok : Turbo.ok (spec (small U) (small M) go (Pace.load p m) g (small s) k u)) :
    shadow (spec (small U) (small M) go (Pace.load p m) g (small s) k u) =
      Tile.down U M slow p g s k (shadow u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have here := Pace.get_load p m (k+1) hi
    simp only [Tile.cash,Nat.succ_ne_zero,↓reduceIte] at here
    let y := p.read (k+1)
    have e : (Pace.load p m).get (k+1)=small y := here
    by_cases lo : small s+small y ≤ small U
    · have low : s+y ≤ U := (Pace.below _ _ _ hs hu).mp lo
      rw [spec,e,ite_eq_left lo,Tile.down,ite_eq_left low,mutate]
    have low : ¬s+y ≤ U := fun a=>lo ((Pace.below _ _ _ hs hu).mpr a)
    have up : small s+small y-small U ≤ small M := by
      by_cases h : small s+small y-small U > small M
      · rw [spec,e,ite_eq_right lo,ite_eq_left h] at ok
        exact (bad u ok).elim
      · simpa using h
    obtain ⟨cap,eq⟩ := Pace.debit _ _ _ _ hs hu hm lo up
    have u1 : ¬small s+small y-small U > small M := by simpa using up
    have u2 : ¬s+y-U > M := by omega
    let z := go (route (g.pick.read (k+1))) u (small (s+y-U))
    have step : spec (small U) (small M) go (Pace.load p m) g (small s) (k+1) u =
      (if z[1024] then z else spec (small U) (small M) go (Pace.load p m) g (small s)
       k (shrink z g.cls (k+1))) := by
      rw [spec,e,ite_eq_right lo,ite_eq_right u1,eq]
    rw [step] at ok ⊢
    cases hz : z[1024]
    · have alt : shadow z = slow (g.pick.read (k+1)) (shadow u) (s+y-U) := sim _ _ _ cap hz
      rw [Tile.down,ite_eq_right low,ite_eq_right u2,←alt]
      simp only [look,hz,Bool.false_eq_true,↓reduceIte] at ok ⊢
      rw [←retreat]
      exact ih (by omega) ok
    · simp [hz,Turbo.ok] at ok
end Seven.Turbo
