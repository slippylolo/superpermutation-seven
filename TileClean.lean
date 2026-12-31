import TileRange
namespace Seven.Tile
open EndNames Tight

def ok (u : Board) := u[1024]=false
def Clean (go : Go) := ∀ v u s, ok (go v u s) → Below (go v u s) u

theorem down_clear (c : Clean go) (h : Held u w g.cls k) (hi : k≤6)
    (yes : ok (down unit cap go p g s k u)) :
    Below (down unit cap go p g s k u) w := by
  induction k generalizing u with
  | zero => simpa only [down] using h.zero
  | succ k ih =>
    by_cases cheap : s+p.read (k+1) ≤ unit
    · simp only [down,cheap,↓reduceIte]
      exact h.clear hi
    have good : s+p.read (k+1)-unit ≤ cap := by
      by_cases bad : s+p.read (k+1)-unit > cap
      · simp [down,cheap,bad,ok] at yes
      · omega
    let z := go (g.pick.read (k+1)) u (s+p.read (k+1)-unit)
    have step : down unit cap go p g s (k+1) u =
      (if z[1024] then z else down unit cap go p g s k (shrink z g.cls (k+1))) := by
      rw [down,ite_eq_right cheap,ite_eq_right (by omega)]
    rw [step] at yes ⊢
    cases hz : z[1024]
    · simp only [hz,Bool.false_eq_true,↓reduceIte] at yes ⊢
      exact ih (((c _ _ _ hz).held h).shrunk (by omega)) (by omega) yes
    · simp [hz,ok] at yes

theorem scan_clear (c : Clean go) (yes : ok (scan t go u s gs)) :
    Below (scan t go u s gs) u := by
  induction gs generalizing u with
  | nil => exact fun _ m=>m
  | cons g gs ih =>
    let q := Tight.read t.dues g.idx
    let k := min g.max (allowed u g.cls)
    let z := down t.unit t.cap go q.paid g s k (change u g.cls k true)
    have step : scan t go u s (g::gs) =
      (if s+q.hi ≤ t.unit then scan t go u s gs else
       if s+cash q.paid k ≤ t.unit then scan t go u s gs else
       if z[1024] then z else scan t go z s gs) := rfl
    rw [step] at yes ⊢
    split <;> rename_i fst
    · simp only [fst,↓reduceIte] at yes; exact ih yes
    simp only [fst,↓reduceIte] at yes
    split <;> rename_i snd
    · simp only [snd,↓reduceIte] at yes; exact ih yes
    simp only [snd,↓reduceIte] at yes
    cases hz : z[1024]
    · simp only [hz,Bool.false_eq_true,↓reduceIte] at yes ⊢
      have hi : k ≤ 6 := Nat.le_trans (Nat.min_le_right _ _) (allowed_le u g.cls)
      have clean : Below z u := down_clear c (marked u g.cls k hi) hi hz
      exact (ih yes).trans clean
    · simp [hz,ok] at yes

theorem walk_clear (t : Book) (k : Nat) : Clean (walk t k) := by
  induction k with
  | zero => intro _ _ _ _; exact fun _ h=>h
  | succ k ih => intro _ _ _ yes;exact scan_clear ih yes
end Seven.Tile
