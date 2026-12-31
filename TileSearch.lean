import TileClean
namespace Seven.Tile
open EndNames Tight

def Checked (t : Book) (go : Go) (u : Board) (s : Nat) (g : Group) :=
  let q := Tight.read t.dues g.idx
  let k := min g.max (allowed u g.cls)
  t.unit < s+q.hi → t.unit < s+cash q.paid k →
    ok (down t.unit t.cap go q.paid g s k (change u g.cls k true))

theorem selected (c : Clean go) (yes : ok (scan t go u s gs)) (mem : b∈gs) :
    ∃ w, Below w u ∧ Checked t go w s b := by
  induction gs generalizing u with
  | nil => simp at mem
  | cons g gs ih =>
    let q := Tight.read t.dues g.idx
    let k := min g.max (allowed u g.cls)
    let z := down t.unit t.cap go q.paid g s k (change u g.cls k true)
    have step : scan t go u s (g::gs) =
      (if s+q.hi ≤ t.unit then scan t go u s gs else
       if s+cash q.paid k ≤ t.unit then scan t go u s gs else
       if z[1024] then z else scan t go z s gs) := rfl
    rw [step] at yes
    have same : Below u u := fun _ a=>a
    rcases List.mem_cons.mp mem with sameG|other
    · rw [sameG]
      refine ⟨u,same,?_⟩
      change t.unit < s+q.hi → t.unit < s+cash q.paid k → ok z
      intro l r
      rw [ite_eq_right (by omega),ite_eq_right (by omega)] at yes
      cases hz : z[1024]
      · exact hz
      · simp [hz,ok] at yes
    by_cases fst : s+q.hi ≤ t.unit
    · rw [ite_eq_left fst] at yes;exact ih yes other
    rw [ite_eq_right fst] at yes
    by_cases snd : s+cash q.paid k ≤ t.unit
    · rw [ite_eq_left snd] at yes;exact ih yes other
    rw [ite_eq_right snd] at yes
    cases hz : z[1024]
    · simp only [hz,Bool.false_eq_true,↓reduceIte] at yes
      have hi : k ≤ 6 := Nat.le_trans (Nat.min_le_right _ _) (allowed_le u g.cls)
      have clean : Below z u := down_clear c (marked u g.cls k hi) hi hz
      obtain ⟨w,h,r⟩ := ih yes other
      exact ⟨w,h.trans clean,r⟩
    · simp [hz,ok] at yes

theorem played (c : Clean go) (held : Held u w g.cls k) (hi : k ≤ 6)
    (yes : ok (down unit cap go p g s k u)) (pos : 1 ≤ j) (low : j≤k)
    (earn : ∀ a, j ≤ a → a ≤ 6 → unit < s+p.read a) :
    s+p.read j-unit ≤ cap ∧
      ∃ q, Held q w g.cls j ∧ ok (go (g.pick.read j) q (s+p.read j-unit)) := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    have use := earn (k+1) low hi
    have cheap : ¬s+p.read (k+1) ≤ unit := by omega
    have good : s+p.read (k+1)-unit ≤ cap := by
      by_cases bad : s+p.read (k+1)-unit > cap
      · simp [down,cheap,bad,ok] at yes
      · omega
    let z := go (g.pick.read (k+1)) u (s+p.read (k+1)-unit)
    have step : down unit cap go p g s (k+1) u =
      (if z[1024] then z else down unit cap go p g s k (shrink z g.cls (k+1))) := by
      rw [down,ite_eq_right cheap,ite_eq_right (by omega)]
    rw [step] at yes
    cases hz : z[1024]
    · simp only [hz,Bool.false_eq_true,↓reduceIte] at yes
      by_cases last : j=k+1
      · rw [last]; exact ⟨good,u,held,hz⟩
      exact ih (((c _ _ _ hz).held held).shrunk (by omega)) (by omega) yes (by omega)
    · simp [hz,ok] at yes

end Seven.Tile
