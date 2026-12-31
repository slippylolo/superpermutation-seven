import SevenPlus.Score
import SevenPlus.Cuts

namespace Seven.Prefix
open ClassTree ShortHoles

def H (n : Nat) := 14*(n/28) + bound (n%28)

theorem H_shift (n : Nat) : H (n+28) = H n + 14 := by
  unfold H
  rw [show (n+28)%28=n%28 by omega]
  omega

theorem H_short (n : Nat) (h : n ≤ 28) : H n = bound n := by
  by_cases e : n=28
  · subst n; decide
  unfold H
  rw [show n%28=n by omega,show n/28=0 by omega]
  simp

theorem H_capacity (n : Nat) : Capacity n (H n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 28
    · rw [H_short n h]; exact .short _ h
    have k := Capacity.split (ih (n-28) (by omega)) (Capacity.short 28 (by decide))
    change Capacity (n-28+28) (H (n-28)+14) at k
    rwa [←H_shift,show n-28+28=n by omega] at k

theorem H_linear (n : Nat) : 2*H n ≤ n ∧ n ≤ 2*H n+5 := by
  have all : (List.range 28).all (fun i => decide (2*bound i ≤ i ∧ i ≤ 2*bound i+5)) = true :=
    by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (n%28) (List.mem_range.mpr (by omega)))
  unfold H
  omega

theorem H_join (n m : Nat) : H n + H m ≤ H (n+m) := by
  have all : (List.range 28).all (fun i => (List.range 28).all
      (fun j => decide (bound i + bound j ≤ H (i+j)))) = true := by decide +kernel
  have a := List.all_eq_true.mp all (n%28) (List.mem_range.mpr (by omega))
  have b := of_decide_eq_true (List.all_eq_true.mp a (m%28) (List.mem_range.mpr (by omega)))
  unfold H at b ⊢
  rw [show (n+m)%28 = (n%28+m%28)%28 by omega]
  omega

theorem H_max (h : Capacity n b) : b ≤ H n := by
  induction h with
  | zero => omega
  | short n h => rw [H_short n h]; omega
  | split _ _ a b => exact Nat.le_trans (Nat.add_le_add a b) (H_join _ _)

def cheapScore (i : Nat) : Int := 4*(i:Int) - 5*(H i : Int)

def Q : Nat → Int
  | 0 => 0
  | n+1 => max (Q n) (cheapScore (n+1))

theorem Q_cheap (i : Nat) : cheapScore i ≤ Q i := by
  cases i with
  | zero => decide
  | succ n => exact Int.le_max_right _ _

theorem Q_linear (i : Nat) : 3*(i:Int) ≤ 2*Q i ∧ 2*Q i ≤ 3*(i:Int)+25 := by
  induction i with
  | zero => decide
  | succ n ih =>
    have h := H_linear (n+1)
    rw [Q]
    unfold cheapScore
    omega

theorem Q_mono (h : i ≤ j) : Q i ≤ Q j := by
  induction j with
  | zero => have : i=0 := by omega
            rw [this]; omega
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq]; omega
    exact Int.le_trans (ih (by omega)) (Int.le_max_left _ _)

theorem Q_join (i j : Nat) : Q i + Q j - 26 ≤ Q (i+j+1) := by
  have := Q_linear i
  have := Q_linear j
  have := Q_linear (i+j+1)
  omega

theorem Q30 : Q 30 = 50 := by decide +kernel

theorem cheapScore_shift (n : Nat) : cheapScore (n+28) = cheapScore n + 42 := by
  simp only [cheapScore,H_shift]
  omega

theorem Q_shift (n : Nat) (lo : 2 ≤ n) : Q (n+28) = Q n + 42 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=1
    · subst n; decide +kernel
    rw [show n+1+28=(n+28)+1 by omega,Q.eq_2 (n+28),Q.eq_2 n,ih (by omega),
      show n+28+1=(n+1)+28 by omega,cheapScore_shift]
    omega

theorem pathScoreBound (p : List V) (ne : p ≠ []) (sp : simple cls p)
    (i : Nat) (budget : openCost p ≤ i) : 5*(p.length : Int) - 26*openCost p ≤ Q i := by
  obtain ⟨ss,h⟩ := Cuts.openPartition p ne sp
  cases h with
  | last g =>
    obtain ⟨n,c,size,_,_,cap⟩ := cheapBounds p ne sp g.2.2
    have bound := cap _ (H_capacity n)
    have cheap := Q_cheap n
    have mono := Q_mono (show n ≤ i by omega)
    unfold cheapScore at cheap
    omega
  | @cut x xs y ys _ _ large _ =>
    rw [simple,List.map_append,List.nodup_append] at sp
    have a := openDensity (x::xs) sp.1
    have b := openDensity (y::ys) sp.2.1
    have q := (Q_linear i).1
    simp only [openCost,Cuts.pathJoin,List.length_append] at budget ⊢
    omega

theorem scoreBound (rs : List Row) (law : lawful rs) (sp : simple cls (states rs)) :
    score rs ≤ Q (units rs) := by
  cases rs with
  | nil => decide
  | cons r rs =>
    have c := (rowAccounts r rs law).2
    have nz : states (r::rs) ≠ [] := by
      obtain ⟨xs,h,_⟩ := endpoints r (lawfulHead _ _ law).1
      simp [h]
    have := pathScoreBound _ nz sp (units (r::rs)) (by omega)
    simpa only [score,c] using this

theorem scoreBudget (rs : List Row) (law : lawful rs) (sp : simple cls (states rs))
    (hi : units rs ≤ i) : score rs ≤ Q i :=
  Int.le_trans (scoreBound rs law sp) (Q_mono hi)

theorem Q_affine (n : Nat) (lo : 2 ≤ n) :
    Q n = Q ((n-2)%28+2) + 42*((n-2)/28 : Nat) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 30
    · rw [show (n-2)%28+2=n by omega,show (n-2)/28=0 by omega]
      omega
    have s := Q_shift (n-28) (by omega)
    rw [show n-28+28=n by omega,ih (n-28) (by omega) (by omega),
      show (n-28-2)%28=(n-2)%28 by omega] at s
    omega

private theorem lawfulParts (l r : List Row) (h : lawful (l++r)) : lawful l ∧ lawful r := by
  induction l with
  | nil => exact ⟨trivial,h⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases r with
      | nil => exact ⟨h,trivial⟩
      | cons => exact ⟨h.1,h.2.2⟩
    | cons y ys =>
      obtain ⟨p,q⟩ := ih h.2.2
      exact ⟨⟨h.1,h.2.1,p⟩,q⟩

theorem intervalScoreBudget (l mid r : List Row) (law : lawful (l++mid++r))
    (sp : simple cls (states (l++mid++r))) (hi : units mid ≤ i) :
    score mid ≤ Q i := by
  have h := (lawfulParts l mid (lawfulParts (l++mid) r law).1).2
  simp only [simple,states,List.flatMap_append,List.map_append,List.nodup_append] at sp
  exact scoreBudget mid h sp.1.2.1 hi

end Seven.Prefix
