import SevenPlus.Distance
import SevenPlus.Count

namespace Seven
open ClassTree

def windows : W → List W
  | [] => []
  | a :: as => if 5 ≤ as.length then (a :: as).take 6 :: windows as else []

theorem windows_start (w : W) (h : 6 ≤ w.length) :
    windows w = w.take 6 :: windows (w.drop 1) := by
  cases w with
  | nil => simp at h
  | cons a as => simp [windows, show 5 ≤ as.length by simpa using h]

theorem windows_short (w : W) (h : w.length < 6) : windows w = [] := by
  cases w with
  | nil => rfl
  | cons a as => simp [windows, show ¬5 ≤ as.length by simp at h; omega]

theorem windows_bound (w : W) (h : 6 ≤ w.length) :
    6 + path dist (windows w) ≤ w.length := by
  induction w with
  | nil => simp at h
  | cons a as ih =>
    rw [windows_start _ h]
    change 6 + path dist ((a :: as).take 6 :: windows as) ≤ _
    by_cases big : 6 ≤ as.length
    · have b := ih big
      have t := shift (a :: as)
      change dist ((a :: as).take 6) (as.take 6) ≤ 1 at t
      rw [windows_start as big] at b ⊢
      simp only [path, List.length_cons]
      omega
    · rw [windows_short as (by omega)]
      simpa [path] using h

def retain : List W → List V
  | [] => []
  | w :: ws => if h : w.length = 6 ∧ w.Nodup then ⟨w,h⟩ :: retain ws else retain ws

theorem kept (ws : List W) : ((retain ws).map Subtype.val).Sublist ws := by
  induction ws with
  | nil => exact .slnil
  | cons w ws ih =>
    simp only [retain]
    split
    · exact .cons_cons w ih
    · exact .cons w ih

theorem forget (p : List V) : path dist (p.map Subtype.val) = path delta p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp_all [path, delta]

def edges : List V → List (V × V)
  | [] => []
  | x :: xs => links x xs

theorem edges_tail (a : V) (p : List V) (e : V × V) (h : e ∈ edges p) :
    e ∈ edges (a :: p) := by
  cases p with
  | nil => simp [edges] at h
  | cons x xs => exact .tail _ h

theorem retained_cons (v : V) (ws : List W) : retain (v.val :: ws) = v :: retain ws := by
  simp [retain, v.property]

theorem front (p r : W) (len : p.length = 7) (e : V × V)
    (lo : p.take 6 = e.1.val) (hi : p.drop 1 = e.2.val) :
    e ∈ edges (retain (windows (p ++ r))) := by
  have room : 6 ≤ (p ++ r).length := by simp [len]; omega
  have more : 6 ≤ ((p ++ r).drop 1).length := by simp [len]
  have first : (p ++ r).take 6 = e.1.val := by
    rw [List.take_append_of_le_length (by omega), lo]
  have second : ((p ++ r).drop 1).take 6 = e.2.val := by
    rw [List.drop_append_of_le_length (by omega), hi,
        List.take_append_of_le_length (by simp [e.2.property.1]),
        List.take_of_length_le (by simp [e.2.property.1])]
  rw [windows_start _ room, windows_start _ more, first, second,
      retained_cons, retained_cons]
  exact .head _

theorem prepend (pre w : W) (room : 6 ≤ w.length) (e : V × V)
    (h : e ∈ edges (retain (windows w))) :
    e ∈ edges (retain (windows (pre ++ w))) := by
  induction pre with
  | nil => exact h
  | cons a as ih =>
    have len : 5 ≤ (as ++ w).length := by simp; omega
    simp only [List.cons_append, windows, len, ↓reduceIte, retain]
    split
    · exact edges_tail _ _ e ih
    · exact ih

theorem edgePresent (w : W) (sup : Almanac.IsSuperpermutation 7 w)
    (e : V × V) (p : W) (len : p.length = 7) (nd : p.Nodup)
    (lo : p.take 6 = e.1.val) (hi : p.drop 1 = e.2.val) :
    e ∈ edges (retain (windows w)) := by
  obtain ⟨l,r,eq⟩ := sup p nd len
  rw [← eq, List.append_assoc]
  exact prepend _ _ (by simp [len]; omega) _ (front p r len e lo hi)

end Seven
