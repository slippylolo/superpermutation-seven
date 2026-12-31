import ArmPricing
namespace Seven.ArmPricing
open Turbo
def S (u : Turbo.Board) (v : Tile.Board) := ok u → shadow u = v
theorem failure {u : Turbo.Board} : S (u.set 1024 true) v := fun h => (bad u h).elim
theorem agree (h : S u v) (good : !u[1024] = true) : !v[1024] = true := by
 have a : ok u := by simpa [ok] using good
 rw [←h a,look];exact good
theorem compose (h : S u v) {g : Board → Board} {f : Tile.Board → Tile.Board}
 (c : ∀ a, S (g a) (f (shadow a))) :
 S (if u[1024] then u else g u) (if v[1024] then v else f v) := by
 cases ha : u[1024]
 · have eq := h ha
   rw [←eq,look]
   simp only [ha,Bool.false_eq_true,↓reduceIte]
   exact c u
 · simp only [↓reduceIte]
   intro no
   simp [ok,ha] at no

def Link (go : Fleet.Action) (old : Stride.Action) :=
 ∀ v k p u, S (go v k p u) (old v k p (shadow u))

def Valid (a : Turbo.Book) (t : Tile.Book) :=
 ∀ i (h : i<5040), (a.dues[i]'h).f.toNat<1000000 → accurate (a.dues[i]'h) (Tight.read t.dues i)
end Seven.ArmPricing
