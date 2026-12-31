import Fleet
import Recoil
import TurboProof

namespace Seven.ArmPricing
open EndNames Tight
def accurate (p : Turbo.Rates) (q : Tile.Rates) :=
 p.hi.toNat=q.hi ∧ ∀ k≤6, (p.get k).toNat = Tile.cash q.paid k

theorem priced (p : Turbo.Rates) (q : Tile.Rates)
    (get : ∀ k≤6, p.get k = Pace.small (Tile.cash q.paid k))
    (high : p.hi=Pace.small q.hi) (bound : q.hi≤q.paid.f)
    (mono : ∀ k≤6,Tile.cash q.paid k≤q.paid.f) (ready : p.f.toNat<1000000) :
    accurate p q := by
 have mx : p.f=Pace.small q.paid.f := get 6 (Nat.le_refl _)
 rw [mx,Pace.small_nat] at ready
 constructor
 · rw [high,Pace.small_nat];omega
 · intro k hk
   have x := mono k hk
   rw [get _ hk,Pace.small_nat];omega

private theorem six (p : Tight.Six) : Tile.cash p 6 = p.f := rfl
private theorem gid (i : Nat) (q : Tile.Rates) (k : Nat) (h : k≤6) :
 (Turbo.convert i q).get k = Pace.small (Tile.cash q.paid k) := Pace.get_load q.paid q.hi k h

private theorem from_mono (t : Tile.Book) (hm : Turbo.Mono t) (i : Nat) (hb : (Tight.read t.dues i).hi ≤ (Tight.read t.dues i).paid.f) (h : i<5040)
    (ready : ((Turbo.stage t).dues[i]'h).f.toNat<1000000) :
 accurate ((Turbo.stage t).dues[i]'h) (Tight.read t.dues i) := by
 let q := Tight.read t.dues i
 have mono : ∀ k≤6,Tile.cash q.paid k≤q.paid.f := by
   intro k h
   have t := hm i k 6 h (Nat.le_refl _)
   rw [←six];unfold q
   exact t
 have bound : q.hi≤q.paid.f := hb
 have entry : ((Turbo.stage t).dues[i]'h) = Turbo.convert i q := by
   simp only [Turbo.stage,Vector.getElem_ofFn,q]
 rw [entry] at ready ⊢
 apply priced _ _ _ _ bound mono ready
 · intro k hk
   exact gid i q k hk
 · simp only [Turbo.convert,Turbo.load,Turbo.small,Nat.min_eq_left bound]


theorem full (q : EndCost.Memo Nat) (v : Six) (k : Nat) (hk : k≤6) :
    Tile.cash (amounts q v) k ≤ (amounts q v).f := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Tile.cash,Tight.amounts,Six.read] <;> omega

theorem limit (d : Code) (u : Tile.Board) (i : Nat) :
    (Tight.read (Tile.prices d u) i).hi ≤ (Tight.read (Tight.dues d) i).f := by
  rw [Tile.price]
  simp only [Tight.dues,Tight.rd,EndCost.build_eq]
  exact full _ _ _ (Tile.allowed_le _ _)

private theorem upper (d : Code) (u : Tile.Board) (i : Nat) :
    (Tight.read (Tile.prices d u) i).hi ≤ (Tight.read (Tile.prices d u) i).paid.f := by
  have h := limit d u i
  rw [Tile.price] at h ⊢
  exact h

theorem table (d : Code) (i : Nat) (h : i<5040)
    (ready : ((Turbo.stage (Tile.book d)).dues[i]'h).f.toNat<1000000) :
 accurate ((Turbo.stage (Tile.book d)).dues[i]'h) (Tight.read (Tile.book d).dues i) := by
 have hb : (Tight.read (Tile.book d).dues i).hi ≤ (Tight.read (Tile.book d).dues i).paid.f := by
   simp only [Tile.book]
   exact upper d (Tile.start d) i
 exact from_mono (Tile.book d) (Turbo.monotone d) i hb h ready

theorem forward (a : accurate p q) (lo : 0<k) (hi : k≤6) : Fleet.cash p k = q.paid.read k := by
 rw [Fleet.cash,a.2 _ hi,Tile.cash,ite_eq_right (show ¬k=0 by omega)]
theorem backward (a : accurate p q) (hi : k≤6) : Recoil.cash p k = ReverseArm.due q.paid k := by
 have m : p.f.toNat=q.paid.f := a.2 6 (Nat.le_refl _)
 unfold Recoil.cash ReverseArm.due
 rw [m]
 split
 · rfl
 · rw [a.2 _ (by omega),Tile.cash,ite_eq_right (show ¬6-k=0 by omega)]

end Seven.ArmPricing
