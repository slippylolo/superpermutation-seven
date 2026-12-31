import Stride
import TileClean
namespace Seven.Stride
open Tile EndNames Tight
def Clean (go : Action) := ∀ v k s u, ok (go v k s u) → Below (go v k s u) u

theorem down_clear (c : Clean go) (h : Held u w g.cls k) (hi : k≤6)
    (yes : ok (Stride.down go p g s k u)) :
    Below (Stride.down go p g s k u) w := by
  induction k generalizing u with
  | zero => simpa only [down] using h.zero
  | succ k ih =>
    by_cases cheap : p.read (k+1) < s
    · simp only [down,cheap,↓reduceIte]
      exact h.clear hi
    let z := go (g.pick.read (k+1)) (k+1) (p.read (k+1)) u
    have step : Stride.down go p g s (k+1) u =
      (if z[1024] then z else Stride.down go p g s k (shrink z g.cls (k+1))) := by
      rw [down,ite_eq_right cheap]
    rw [step] at yes ⊢
    cases hz : z[1024]
    · simp only [hz,Bool.false_eq_true,↓reduceIte] at yes ⊢
      exact ih (((c _ _ _ _ hz).held h).shrunk (by omega)) (by omega) yes
    · simp [hz,ok] at yes

theorem scan_clear (c : Clean go) (yes : ok (Stride.scan t go u s gs)) :
    Below (Stride.scan t go u s gs) u := by
  induction gs generalizing u with
  | nil => exact fun _ m=>m
  | cons g gs ih =>
    let q := Tight.read t.dues g.idx
    let k := min g.max (allowed u g.cls)
    let z := Stride.down go q.paid g s k (change u g.cls k true)
    have step : Stride.scan t go u s (g::gs) =
      (if q.hi < s then Stride.scan t go u s gs else
       if cash q.paid k < s then Stride.scan t go u s gs else
       if z[1024] then z else Stride.scan t go z s gs) := rfl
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
      have clean : Below z u := down_clear c (Tile.marked u g.cls k hi) hi hz
      exact (ih yes).trans clean
    · simp [hz,ok] at yes

def Checked (t : Book) (go : Action) (u : Board) (s : Nat) (g : Group) :=
  let q := Tight.read t.dues g.idx
  let k := min g.max (allowed u g.cls)
  s ≤ q.hi → s ≤ cash q.paid k →
    ok (Stride.down go q.paid g s k (change u g.cls k true))

theorem selected (c : Clean go) (yes : ok (Stride.scan t go u s gs)) (mem : b∈gs) :
    ∃ w, Below w u ∧ Checked t go w s b := by
  induction gs generalizing u with
  | nil => simp at mem
  | cons g gs ih =>
    let q := Tight.read t.dues g.idx
    let k := min g.max (allowed u g.cls)
    let z := Stride.down go q.paid g s k (change u g.cls k true)
    have step : Stride.scan t go u s (g::gs) =
      (if q.hi < s then Stride.scan t go u s gs else
       if cash q.paid k < s then Stride.scan t go u s gs else
       if z[1024] then z else Stride.scan t go z s gs) := rfl
    rw [step] at yes
    have same : Below u u := fun _ a=>a
    rcases List.mem_cons.mp mem with sameG|other
    · rw [sameG]
      refine ⟨u,same,?_⟩
      change s ≤ q.hi → s ≤ cash q.paid k → ok z
      intro l r
      rw [ite_eq_right (by omega),ite_eq_right (by omega)] at yes
      cases hz : z[1024]
      · exact hz
      · simp [hz,ok] at yes
    by_cases fst : q.hi < s
    · rw [ite_eq_left fst] at yes;exact ih yes other
    rw [ite_eq_right fst] at yes
    by_cases snd : cash q.paid k < s
    · rw [ite_eq_left snd] at yes;exact ih yes other
    rw [ite_eq_right snd] at yes
    cases hz : z[1024]
    · simp only [hz,Bool.false_eq_true,↓reduceIte] at yes
      have hi : k ≤ 6 := Nat.le_trans (Nat.min_le_right _ _) (allowed_le u g.cls)
      have clean : Below z u := down_clear c (Tile.marked u g.cls k hi) hi hz
      obtain ⟨w,h,r⟩ := ih yes other
      exact ⟨w,h.trans clean,r⟩
    · simp [hz,ok] at yes

theorem played (c : Clean go) (held : Held u w g.cls k) (hi : k ≤ 6)
    (yes : ok (Stride.down go p g s k u)) (pos : 1 ≤ j) (low : j≤k)
    (earn : ∀ a, j ≤ a → a ≤ 6 → s ≤ p.read a) :
      ∃ q, Held q w g.cls j ∧ ok (go (g.pick.read j) j (p.read j) q) := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    have use := earn (k+1) low hi
    have cheap : ¬p.read (k+1) < s := by omega
    let z := go (g.pick.read (k+1)) (k+1) (p.read (k+1)) u
    have step : Stride.down go p g s (k+1) u =
      (if z[1024] then z else Stride.down go p g s k (shrink z g.cls (k+1))) := by
      rw [down,ite_eq_right cheap]
    rw [step] at yes
    cases hz : z[1024]
    · simp only [hz,Bool.false_eq_true,↓reduceIte] at yes
      by_cases last : j=k+1
      · rw [last]; exact ⟨u,held,hz⟩
      exact ih (((c _ _ _ _ hz).held held).shrunk (by omega)) (by omega) yes (by omega)
    · simp [hz,ok] at yes

end Seven.Stride
