import PaceDown

namespace Seven.Pace
open EndNames Tight

theorem wide_ok (h : k≤6) :
    wide a b go p g s k u = down a b go p g s k u := by
  have hq : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem staged (t : Tile.Book) (i : Nat) (h : i < (stage t).dues.data.size) :
    (stage t).dues.data[i] = convert (Tight.read t.dues i) := by
  have hi : i < t.dues.data.size := by simpa [stage] using h
  simp [stage,Tight.read,hi]

theorem scan_ok (sim : Sim go slow) (hu : t.unit≤100000) (hm : t.cap≤100000) (hs : s≤100000)
    (ok : Tile.ok (scan (stage t) go u (small s) gs)) :
    scan (stage t) go u (small s) gs = Tile.scan t slow u s gs := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih =>
    have good : g.idx < (stage t).dues.data.size := by
      by_cases h : g.idx < (stage t).dues.data.size
      · exact h
      · simp [scan,h,Tile.ok] at ok
    let p := Tight.read t.dues g.idx
    let k := min g.max (Tile.allowed u g.cls)
    have kh : k ≤ 6 := Nat.le_trans (Nat.min_le_right _ _) (Tile.allowed_le _ _)
    let w := Tile.change u g.cls k true
    let z := down (small t.unit) (small t.cap) go (load p.paid p.hi) g (small s) k w
    let y := Tile.down t.unit t.cap slow p.paid g s k w
    have normal : Tile.scan t slow u s (g::gs) =
      if s+p.hi ≤ t.unit then Tile.scan t slow u s gs else
      if s+Tile.cash p.paid k ≤ t.unit then Tile.scan t slow u s gs else
      if y[1024] then y else Tile.scan t slow y s gs := rfl
    have quick : scan (stage t) go u (small s) (g::gs) =
      if s+p.hi ≤ t.unit then scan (stage t) go u (small s) gs else
      if s+Tile.cash p.paid k ≤ t.unit then scan (stage t) go u (small s) gs else
      if z[1024] then z else scan (stage t) go z (small s) gs := by
      rw [scan,dite_eq_left good,staged]
      simp only [wide_ok (k:=min _ _) kh]
      change (if small s+small p.hi ≤ small t.unit then _ else
        if small s+(load p.paid p.hi).get k ≤ small t.unit then _ else _) = _
      simp only [get_load _ _ _ kh,below _ _ _ hs hu]
      rfl
    rw [normal,quick]
    rw [quick] at ok
    by_cases a : s+p.hi ≤ t.unit
    · simp only [a,↓reduceIte] at ok ⊢;exact ih ok
    simp only [a,↓reduceIte] at ok ⊢
    by_cases b : s+Tile.cash p.paid k ≤ t.unit
    · simp only [b,↓reduceIte] at ok ⊢;exact ih ok
    simp only [b,↓reduceIte] at ok ⊢
    cases h : z[1024]
    · have he : z=y := simulation sim hu hm hs kh h
      rw [←he]
      simp only [h,Bool.false_eq_true,↓reduceIte] at ok ⊢
      exact ih ok
    · simp [Tile.ok,h] at ok

theorem walk_ok (t : Tile.Book) (hu : t.unit≤100000) (hm : t.cap≤100000) (k : Nat) :
    Sim (walk (stage t) k) (Tile.walk t k) := by
  induction k with
  | zero => intro _ _ _ _ _;rfl
  | succ k ih =>
    intro v u s hs ok
    by_cases h : v < Tile.moves.data.size
    · simp only [walk,h,↓reduceDIte,Tile.walk,Tight.read] at ok ⊢
      exact scan_ok ih hu hm hs ok
    · simp [walk,h,Tile.ok] at ok

theorem same (d : Code) (h : check d=true) : Tile.check d=true := by
  let t := Tile.book d
  let u := Tile.start d
  change run t u=true at h
  simp only [run,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨le,hi⟩,ok⟩ := h
  have sim := walk_ok t hi (Nat.le_trans le hi) 137
  have eq := scan_ok (s:=0) sim hi (Nat.le_trans le hi) (by omega) ok
  simp only [Tile.check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  refine ⟨le,?_⟩
  change Tile.ok (Tile.scan t (Tile.walk t 137) u 0 Tile.starts)
  rw [←eq]
  exact ok

theorem check_ok (d : Code) (h : check d=true) : EndCost.generic (Front.graph d)=true :=
  Tile.check_ok d (same d h)
end Seven.Pace
