import SevenPlus.Positive

namespace Seven
open ClassTree

def openCost (p : List V) : Int := (path delta p : Int) - p.length + 2
def cycleCost (w : List V) : Int := (tour delta w : Int) - w.length + 1

def OpenSix := ∀ p, simple cls p → (p.length : Int) ≤ 6 * openCost p
def OpenEleven := ∀ p, simple cls p → 2 * (p.length : Int) ≤ 11 * openCost p + 5

theorem via_last (x y z : V) (ws : List V) :
    via delta x (ws ++ [y]) z = via delta x ws y + delta y z := by
  induction ws generalizing x with
  | nil => rfl
  | cons a as ih => simp [via, ih, Nat.add_assoc]

theorem turn (x y : V) (zs : List V) :
    tour delta (y :: (zs ++ [x])) = tour delta (x :: y :: zs) := by
  simp only [tour, via, via_last, Nat.add_comm]

theorem finish_last (x y : V) (ws : List V) : finish x (ws ++ [y]) = y := by
  induction ws generalizing x with
  | nil => rfl
  | cons a as ih => exact ih a

theorem lightClosing (density : OpenEleven) (x : V) (xs : List V)
    (sp : simple cls (x :: xs))
    (bad : 11 * cycleCost (x :: xs) < 2 * ((x :: xs).length - (1 : Int))) :
    delta (finish x xs) x ≤ 1 := by
  have h := density _ sp
  unfold openCost at h
  simp only [cycleCost, tour] at bad
  rw [via_cost, links_cost] at bad
  omega

theorem lightPrefix (density : OpenEleven) (x : V) (xs tail : List V)
    (sp : simple cls (x :: (xs ++ tail)))
    (bad : 11 * cycleCost (x :: (xs ++ tail)) <
      2 * ((x :: (xs ++ tail)).length - (1 : Int))) :
    path delta (x :: xs) ≤ xs.length := by
  induction xs generalizing x tail with
  | nil => simp [path]
  | cons y ys ih =>
    let zs := ys ++ tail
    let rotated := y :: (zs ++ [x])
    have perm : rotated.Perm (x :: y :: zs) := by
      change ((y :: zs) ++ [x]).Perm (x :: y :: zs)
      simpa using (List.perm_middle (a := x) (l₁ := y :: zs) (l₂ := []))
    have nd : simple cls rotated := (perm.map cls).nodup_iff.mpr sp
    have len := perm.length_eq
    have same : cycleCost rotated = cycleCost (x :: y :: zs) := by
      unfold cycleCost
      rw [len, show tour delta rotated = tour delta (x :: y :: zs) from turn x y zs]
    have br : 11 * cycleCost rotated < 2 * (rotated.length - (1 : Int)) := by
      rw [len, same]; exact bad
    have first := lightClosing density y (zs ++ [x]) nd br
    rw [finish_last] at first
    simp only [rotated, zs, List.append_assoc] at nd br
    have rest := ih y (tail ++ [x]) nd br
    simp only [path, List.length_cons]
    omega

theorem cycleDensity (six : OpenSix) (density : OpenEleven)
    (w : List V) (sp : simple cls w) (R : K → Prop)
    (shared : ∃ a, ∀ b, (R b ∧ hits cls w b) ↔ b = a)
    (fresh : ∃ b, hits cls w b ∧ ¬ R b) :
    2 * ((w.length : Int) - 1) ≤ 11 * cycleCost w := by
  have close := closePositive w sp R shared fresh
  have size := six w sp
  by_cases bad : 11 * cycleCost w < 2 * ((w.length : Int) - 1)
  · cases w with
    | nil => simp [path, tour] at close
    | cons x xs =>
      have bound := lightPrefix density x xs [] (by simpa using sp) (by simpa using bad)
      simp only [openCost, cycleCost, List.length_cons] at size bad ⊢
      omega
  · omega

theorem forestDensity (six : OpenSix) (density : OpenEleven)
    (ws : List (List V)) (R : K → Prop) (tree : attaches cls R ws) :
    2 * added ws ≤ 11 * ((tours delta ws : Int) - added ws) := by
  induction ws generalizing R with
  | nil => simp [added, tours]
  | cons w ws ih =>
    obtain ⟨sp,one,new,rest⟩ := tree
    have h := cycleDensity six density w sp R one new
    have t := ih _ rest
    simp only [cycleCost, added, tours, List.map_cons, List.sum_cons] at *
    omega

theorem treeDensity (six : OpenSix) (density : OpenEleven)
    (p : List V) (ws : List (List V)) (sp : simple cls p)
    (tree : attaches cls (hits cls p) ws) : 131 ≤ cost delta p ws := by
  have h := density p sp
  have t := forestDensity six density ws _ tree
  have n := countTree cls catalogue.univ catalogue.nodup catalogue.full ws (p.map cls) sp tree
  simp only [List.length_map, catalogue.size] at n
  unfold cost openCost at *
  omega
end Seven
