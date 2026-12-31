import SevenPlus.Signature

namespace Seven

def Fits (a b : W) (k : Nat) :=
  ∀ i : Fin 6, k + i.val < 6 → a[k + i.val]? = b[i.val]?

instance (a b : W) (k : Nat) : Decidable (Fits a b k) := by
  unfold Fits
  infer_instance

def search (a b : W) : Nat → Nat
  | 0 => 6
  | n+1 => if Fits a b (6-(n+1)) then 6-(n+1) else search a b n

def dist (a b : W) := search a b 6
def delta (a b : V) := dist a.val b.val

theorem search_ok (a b : W) (n : Nat) : Fits a b (search a b n) := by
  induction n with
  | zero => intro i h; simp [search] at h; omega
  | succ n ih => simp only [search]; split <;> assumption

theorem search_le (a b : W) (n k : Nat) (lo : 6-n ≤ k) (fit : Fits a b k) :
    search a b n ≤ k := by
  induction n with
  | zero => exact lo
  | succ n ih =>
    simp only [search]
    split
    · exact lo
    · apply ih
      have : k ≠ 6-(n+1) := by grind
      omega

theorem dist_le (a b : W) (k : Nat) (h : Fits a b k) : dist a b ≤ k :=
  search_le a b 6 k (by omega) h

theorem triangle : ClassTree.Triangle dist := by
  intro a b c
  apply dist_le
  intro i h
  let j : Fin 6 := ⟨dist b c + i.val, by omega⟩
  have ab : Fits a b (dist a b) := search_ok a b 6
  have bc : Fits b c (dist b c) := search_ok b c 6
  have t := ab j (by dsimp [j]; omega)
  simpa [j, Nat.add_assoc] using t.trans (bc i (by omega))

theorem triangleV : ClassTree.Triangle delta :=
  fun a b c => triangle a.val b.val c.val

theorem fits_iff (a b : V) (k : Nat) :
    Fits a.val b.val k ↔ a.val.drop k = b.val.take (6-k) := by
  constructor
  · intro f
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, List.getElem?_take]
    split
    · exact f ⟨i, by omega⟩ (by simp; omega)
    · have := a.property.1
      apply List.getElem?_eq_none
      omega
  · intro eq i h
    have e := congrArg (fun z : W => z[i.val]?) eq
    simpa [List.getElem?_drop, List.getElem?_take, show i.val < 6-k by omega] using e

theorem shift (w : W) : dist (w.take 6) ((w.drop 1).take 6) ≤ 1 := by
  apply dist_le
  intro i h
  simp only [List.getElem?_take, List.getElem?_drop, h, i.isLt, ↓reduceIte]

theorem mandatory (p : W) (len : p.length = 7) (nd : p.Nodup) :
    dist (p.take 6) (p.drop 1) = 1 := by
  have e : (p.drop 1).take 6 = p.drop 1 := by apply List.take_of_length_le; simp [len]
  have bound := shift p
  rw [e] at bound
  by_cases zero : dist (p.take 6) (p.drop 1) = 0
  · have f : Fits (p.take 6) (p.drop 1) (dist (p.take 6) (p.drop 1)) :=
      search_ok _ _ _
    rw [zero] at f
    have h := f 0 (by decide)
    cases p with
    | nil => simp at len
    | cons a as =>
      cases as with
      | nil => simp at len
      | cons b bs => simp at h; simp [h] at nd
  · omega
end Seven
