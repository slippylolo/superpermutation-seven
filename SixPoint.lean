import ShortRules

section

namespace Seven.Losses137
open Cuts Cuts.Early Cuts.Early.LossTest ClassTree
set_option maxHeartbeats 1000000

theorem coarse (ks : Strings) (h : ∀ s ∈ ks, good s) :
    2*total earning ks+6*(ks.length:Int) ≤ total charge ks := by
  induction ks with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨n,e,z,_,low,_⟩ := cheapBounds x (h x (.head _)).1 (h x (.head _)).2.1 (h x (.head _)).2.2
    have := ih (fun s m => h s (.tail _ m))
    simp only [total_cons,List.length_cons,earning,charge]
    omega

def possible (ks : Strings) (s c d : Int) :=
  bounds c d ks.length ∧ c+2*d+6*(ks.length:Int) ≤ 78 ∧
  (∀ u ∈ ks, 18 ≤ openCost u → openCost u ≤ 28 → 0 < score u →
    budget 1 (openCost u).toNat ks.length < s) ∧
  (∀ u v rest, ks.Perm ([u,v]++rest) → tiny u → tiny v →
    budget 2 (openCost u + openCost v).toNat ks.length < s)

theorem necessary (a : Account q w ks s ell) :
    possible ks s (Reflection.attached q) (Reflection.loss q) := by
  obtain ⟨x,y⟩ := totals a
  rw [x,y]
  refine ⟨profile a, ?_, fun _ m l h p => mediumRule a m l h p,
    fun _ _ _ re t v => pairRule a re t v⟩
  have := a.gains
  have := a.charges
  have := coarse ks a.cut.allGood
  omega

def Remaining : Prop :=
  ∀ q rs b, Reflection.Eligible q rs b → 62 < Prefix.score (Prefix.terminal rs) →
    24 < Reflection.attached q + 5*Reflection.loss q →
    ∀ w ks s ell, Account q w ks s ell →
      possible ks s (Reflection.attached q) (Reflection.loss q) →
      (Micro.loss w ≤ 4 → 14 ≤ cycleCost w → 25 ≤ cycleCost w + 4*Micro.loss w →
        total charge ks ≤ 124 → 7+s+4*ell ≤ total score ks → ¬ sparse124 ks (s+4*ell)) ∧
      (5 ≤ Micro.loss w → cycleCost w ≤ 62 → 35 ≤ total earning ks →
        3+(cycleCost w-1)+s ≤ total score ks → ¬ highObstruction ks (s+cycleCost w-1))

theorem reduce (h : Remaining) : Reflection.RemainingLosses := by
  intro q rs b e hi cost
  constructor
  · intro w ks s ell a
    exact (h q rs b e hi cost w ks s ell a (necessary a)).1
  · intro w ks s ell a
    exact (h q rs b e hi cost w ks s ell a (necessary a)).2
end Seven.Losses137

end

section

namespace Seven.HighLoss
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest Losses137
set_option maxHeartbeats 3000000

def medium (u : List V) := 18 ≤ openCost u ∧ openCost u ≤ 28 ∧ 0 < score u
def long (u : List V) := 29 ≤ openCost u ∧ 0 < score u
def gap (u : List V) := 5*charge u-11*earning u-28

theorem holes (h : good u) (small : openCost u ≤ 28) :
    (0 < score u → tiny u ∨ medium u) ∧
    (-2 ≤ gap u) ∧
    (gap u < 0 → tiny u ∨ openCost u = 24 ∧ 0 < score u) ∧
    (medium u → openCost u ≠ 20 → openCost u ≠ 24 → 2 ≤ gap u) := by
  obtain ⟨r,eq,z,b,_,_⟩ := cheapBounds _ h.1 h.2.1 h.2.2
  have t := b (by omega)
  simp only [ShortHoles.bound] at t
  simp only [medium,tiny,gap,score,earning,charge,eq]
  repeat' split at t
  all_goals first | omega | (by_cases e : r = 16 <;> omega)

theorem largeGap (h : good u) (big : 29 ≤ openCost u) : 0 ≤ gap u := by
  have a := (single u h).1
  unfold gap
  have hi : 30 ≤ charge u := by unfold charge;omega
  by_cases e : earning u ≤ 11 <;> omega
end Seven.HighLoss

end

section

namespace Seven.HighLoss
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest Losses137
set_option maxHeartbeats 3000000

def separate (xs : Strings) :=
  ∀ x y rest, xs.Perm (x::y::rest) → tiny x → tiny y → False

theorem positive (f : List V → Int) (xs : Strings)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons]
    have := h x (.head _)
    have := ih (fun x m => h x (.tail _ m))
    omega

theorem sumLower (f : List V → Int) (xs : Strings)
    (sep : separate xs)
    (h : ∀ x ∈ xs, -2 ≤ f x ∧ (f x < 0 → tiny x)) : -2 ≤ total f xs := by
  by_cases found : ∃ x ∈ xs, f x < 0
  · obtain ⟨x,m,n⟩ := found
    obtain ⟨l,r,e⟩ := List.append_of_mem m
    have re : xs.Perm (x::(l++r)) := by rw [e];exact List.perm_middle
    have lo : ∀ y ∈ l++r, 0 ≤ f y := by
      intro y hit
      obtain ⟨i,j,eq⟩ := List.append_of_mem hit
      have pp : (l++r).Perm (y::(i++j)) := by rw [eq];exact List.perm_middle
      by_cases neg : f y < 0
      · exact (sep x y _ (re.trans (pp.cons x)) ((h x m).2 n)
          ((h y (re.mem_iff.mpr (.tail _ hit))).2 neg)).elim
      · omega
    have low := positive f _ lo
    rw [total_append] at low
    have := (h x m).1
    rw [e,total_append,total_cons]
    omega
  · have low : 0 ≤ total f xs := by
      apply positive
      intro x m
      by_cases neg : f x < 0
      · exact (found ⟨x,m,neg⟩).elim
      · omega
    omega

theorem totalGap (xs : Strings) :
    total gap xs = 5*total charge xs - 11*total earning xs - 28*(xs.length:Int) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total_cons,gap,List.length_cons];omega

theorem budgets (n k : Nat) (hi : 9 ≤ k) :
    19 ≤ budget 2 n k ∧ 8 ≤ budget 1 n k ∧
    (n=20 ∨ n=24 → 13 ≤ budget 1 n k) := by
  unfold budget
  simp only [Nat.reduceEqDiff,↓reduceIte]
  refine ⟨?_,?_,?_⟩
  · repeat' first | omega | split
  · repeat' first | omega | split
  · rintro (rfl|rfl) <;> simp <;> split <;> omega

theorem budgets8 (n k : Nat) (hi : 8 ≤ k) :
    12 ≤ budget 2 n k ∧ 2 ≤ budget 1 n k ∧
    (n=20 ∨ n=24 → 7 ≤ budget 1 n k) := by
  unfold budget
  simp only [Nat.reduceEqDiff,↓reduceIte]
  refine ⟨?_,?_,?_⟩
  · repeat' first | omega | split
  · repeat' first | omega | split
  · rintro (rfl|rfl) <;> simp <;> repeat' first | omega | split

theorem many (a : Account q w ks s ell) (heavy : 5 ≤ Micro.loss w) (k : 9 ≤ ks.length ∨ 8 ≤ ks.length ∧ 14 ≤ cycleCost w) :
    ks.length ≤ 10 ∧
    5*(cycleCost w+s)+11*(Micro.loss w+ell)+28*(ks.length:Int) ≤ 362 ∧
    separate ks ∧ (∀ u ∈ ks, ¬medium u) ∧ (∃ u ∈ ks, long u) := by
  have c := a.cost
  have d := a.restLoss
  have sc := a.restCost
  have g := a.gains
  have b := a.charges
  have scr := a.scores
  have cap := coarse _ a.cut.allGood
  have sep : separate ks := by
    intro x y rest re tx ty
    have h := pairRule a (rest:=rest) re tx ty
    have t := (budgets8 (openCost x + openCost y).toNat ks.length (by omega)).1
    omega
  have bad (x : List V) (m : x ∈ ks) (h : medium x) :
      (9 ≤ ks.length ∧ 9 ≤ s ∨ 8 ≤ ks.length ∧ 17 ≤ cycleCost w+s) ∧ openCost x ≠ 20 ∧ openCost x ≠ 24 := by
    have t := mediumRule a m h.1 h.2.1 h.2.2
    rcases k with k|k
    · have z := (budgets (openCost x).toNat _ k).2
      omega
    · have z := (budgets8 (openCost x).toNat _ k.1).2
      omega
  have low (x : List V) (m : x ∈ ks) : -2 ≤ gap x ∧ (gap x < 0 → tiny x) := by
    by_cases small : openCost x ≤ 28
    · obtain ⟨_,lo,neg,_⟩ := holes (a.cut.allGood x m) small
      refine ⟨lo,fun n => ?_⟩
      rcases neg n with tn|⟨eq,p⟩
      · exact tn
      · have := bad x m ⟨by omega,small,p⟩
        omega
    · have := largeGap (a.cut.allGood x m) (by omega)
      exact ⟨by omega,fun h => by omega⟩
  have tot := sumLower gap ks sep low
  have eq := totalGap ks
  have noM (x : List V) (m : x ∈ ks) (h : medium x) : False := by
    obtain ⟨sl,n1,n2⟩ := bad x m h
    have high := (holes (a.cut.allGood x m) h.2.1).2.2.2 h n1 n2
    obtain ⟨l,r,e⟩ := List.append_of_mem m
    have re : ks.Perm (x::(l++r)) := by rw [e];exact List.perm_middle
    have sep' : separate (l++r) := by
      intro y z rest pr ty tz
      have rot : (x::y::z::rest).Perm (y::z::x::rest) :=
        (List.Perm.swap y x _).trans ((List.Perm.swap z x _).cons y)
      exact sep y z _ ((re.trans (pr.cons x)).trans rot) ty tz
    have lower := sumLower gap (l++r) sep' (fun y t => low y (re.mem_iff.mpr (.tail _ t)))
    rw [e,total_append,total_cons] at tot
    have e2 : total gap ks = gap x + total gap (l++r) := by
      rw [e,total_append,total_cons,total_append];omega
    omega
  refine ⟨by omega,by omega,sep,noM,?_⟩
  by_cases big : ∃ u ∈ ks, long u
  · exact big
  have small (x : List V) (m : x ∈ ks) (p : 0 < score x) : tiny x := by
    by_cases l : 29 ≤ openCost x
    · exact (big ⟨x,m,l,p⟩).elim
    rcases (holes (a.cut.allGood x m) (by omega)).1 p with t|v
    · exact t
    · exact (noM x m v).elim
  have hi (x : List V) (m : x ∈ ks) : score x ≤ 3 := by
    by_cases p : 0 < score x
    · have := small x m p
      unfold tiny at this
      omega
    · omega
  have nop (x y : List V) (hit : positivePair ks x y) : False := by
    obtain ⟨p,t,r,re⟩ := hit
    exact sep x y _ re (small _ (re.mem_iff.mpr (by simp)) p)
      (small _ (re.mem_iff.mpr (by simp)) t)
  have := (onlyOne ks hi nop).1
  omega
end Seven.HighLoss

end

section

namespace Seven.Cost137.Low
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest Losses137 HighLoss
set_option maxHeartbeats 3000000

def narrow (r : Int) := r=20 ∨ r=23 ∨ r=24 ∨ r=27 ∨ r=28

theorem budgetNarrow (k : Nat) (many : 8 ≤ k) (h : narrow n) :
    7 ≤ budget 1 n.toNat k := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    simp [budget] <;> repeat' first | omega | split

theorem restrict (a : Account q w ks s l) (many : 8 ≤ ks.length)
    (small : s ≤ 7) (m : u ∈ ks) (n : narrow (openCost u)) : score u ≤ 0 := by
  apply Int.le_of_not_gt
  intro pos
  have b := budgetNarrow _ many n
  unfold narrow at n
  have c := mediumRule a m (by omega) (by omega) pos
  omega

def broad (u : List V) := 7*charge u - 15*earning u - 40
def focus (u : List V) := 7*charge u - 17*earning u - 36

theorem widePoint (g : good u) : -2 ≤ broad u ∧ (broad u < 0 → tiny u) := by
  unfold broad
  by_cases big : 29 ≤ openCost u
  · have b := (single _ g).1
    have c : charge u = openCost u+1 := rfl
    omega
  obtain ⟨r,eq,z,b,_,_⟩ := cheapBounds _ g.1 g.2.1 g.2.2
  have t := b (by omega)
  simp only [ShortHoles.bound] at t
  simp only [tiny,score,earning,charge,eq]
  repeat' split at t
  all_goals first | omega | (by_cases e : r = 16 <;> omega)

theorem localPoint (g : good u)
    (m : narrow (openCost u) → score u ≤ 0) (l : 29 ≤ openCost u → score u ≤ 0) :
    -6 ≤ focus u ∧ (focus u < 0 → tiny u) := by
  unfold focus
  by_cases big : 29 ≤ openCost u
  · have b := l big
    have c : charge u = openCost u+1 := rfl
    unfold score at b
    omega
  obtain ⟨r,eq,z,b,_,_⟩ := cheapBounds _ g.1 g.2.1 g.2.2
  have t := b (by omega)
  simp only [ShortHoles.bound] at t
  simp only [narrow,tiny,score,earning,charge,eq] at m ⊢
  repeat' split at t
  all_goals first | omega | (by_cases e : r = 13 <;> first | omega | (by_cases f : r = 16 <;> omega))

theorem sumBroad (xs : Strings) :
    total broad xs = 7*total charge xs-15*total earning xs-40*(xs.length:Int) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total_cons,broad,List.length_cons];omega

theorem sumFocus (xs : Strings) :
    total focus xs = 7*total charge xs-17*total earning xs-36*(xs.length:Int) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total_cons,focus,List.length_cons];omega
end Seven.Cost137.Low

end

section

namespace Seven.Cost137.Low
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest Losses137 HighLoss

theorem singleError (f : List V → Int) (xs : Strings)
    (sep : separate xs) (nn : 0 ≤ v)
    (h : ∀ x ∈ xs, -v ≤ f x ∧ (f x < 0 → tiny x)) : -v ≤ total f xs := by
  by_cases found : ∃ x ∈ xs, f x < 0
  · obtain ⟨x,m,n⟩ := found
    obtain ⟨l,r,e⟩ := List.append_of_mem m
    have re : xs.Perm (x::(l++r)) := by rw [e];exact List.perm_middle
    have lo : ∀ y ∈ l++r, 0 ≤ f y := by
      intro y hit
      obtain ⟨i,j,eq⟩ := List.append_of_mem hit
      have pp : (l++r).Perm (y::(i++j)) := by rw [eq];exact List.perm_middle
      by_cases neg : f y < 0
      · exact (sep x y _ (re.trans (pp.cons x)) ((h x m).2 n)
          ((h y (re.mem_iff.mpr (.tail _ hit))).2 neg)).elim
      · omega
    have low := HighLoss.positive f _ lo
    rw [total_append] at low
    have := (h x m).1
    rw [e,total_append,total_cons]
    omega
  have low : 0 ≤ total f xs := by
    apply HighLoss.positive
    intro x m
    exact Int.le_of_not_gt (fun bad => found ⟨x,m,bad⟩)
  omega

private theorem totalsNeg (xs : Strings) : total (fun u => -score u) xs = -total score xs := by
  induction xs with
  | nil => simp [total]
  | cons u us ih => simp only [total_cons];omega

theorem lowEight (a : Account q w ks s l) (many : 8 ≤ ks.length)
    (sz : 14 ≤ cycleCost w) (hi : Micro.loss w ≤ 4)
    (big : 26 ≤ cycleCost w+4*Micro.loss w)
    (nl : ∀ u ∈ ks, 29 ≤ openCost u → score u ≤ 0) :
    cycleCost w=14 ∧ Micro.loss w=3 ∧ s=3 ∧ l=0 ∧ ks.length=8 := by
  have path := coarse _ a.cut.allGood
  have charges := a.charges
  have earn := a.gains
  have totalScore := a.scores
  have sd := a.restCost
  have ld := a.restLoss
  have d := a.loss
  have sep : separate ks := by
    intro x y rest re tx ty
    have c := pairRule a (rest:=rest) re tx ty
    have t := (budgets8 (openCost x + openCost y).toNat ks.length many).1
    omega
  have broadSum := sumLower broad ks sep (fun u m => widePoint (a.cut.allGood u m))
  rw [sumBroad] at broadSum
  have upper : s ≤ 7 := by omega
  have lower : 3 ≤ s := by
    by_cases yes : 3 ≤ s
    · exact yes
    have pos (u : List V) (m : u ∈ ks) (ps : 0 < score u) : tiny u := by
      by_cases big : 29 ≤ openCost u
      · have := nl u m big;omega
      rcases (holes (a.cut.allGood u m) (by omega)).1 ps with hit|med
      · exact hit
      have b := mediumRule a m med.1 med.2.1 ps
      have t := (budgets8 (openCost u).toNat ks.length many).2.1
      omega
    have h := singleError (fun u => -score u) ks sep (v:=3) (by omega) (by
      intro x m
      by_cases y : 0 < score x
      · have z := pos x m y
        refine ⟨?_,fun _ => z⟩
        unfold tiny at z
        omega
      · omega)
    rw [totalsNeg] at h
    omega
  have c := singleError focus ks sep (v:=6) (by omega) (fun u m =>
    localPoint (a.cut.allGood u m) (restrict a many upper m) (nl u m))
  rw [sumFocus] at c
  omega
end Seven.Cost137.Low

end

section

namespace Seven.Cost137.Six
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest Losses137 HighLoss Low
set_option maxHeartbeats 4000000

theorem point (g : good u) (v : score u ≤ 6) :
    3*earning u ≤ charge u-2 ∧ -6 ≤ focus u ∧ (focus u < 0 → tiny u) := by
  unfold focus
  by_cases big : 29 ≤ openCost u
  · have c : charge u = openCost u+1 := rfl
    unfold score at v
    omega
  obtain ⟨r,eq,z,b,_,_⟩ := cheapBounds _ g.1 g.2.1 g.2.2
  have t := b (by omega)
  simp only [ShortHoles.bound] at t
  simp only [tiny,score,earning,charge,eq] at v ⊢
  repeat' split at t
  all_goals first | omega | (by_cases e : r = 13 <;> omega) | (by_cases e : r = 16 <;> omega) | (by_cases e : r = 20 <;> omega)

theorem points (ks : Strings) (ok : ∀ u ∈ ks, good u ∧ score u ≤ 6) :
    3*total earning ks ≤ total charge ks - 2*(ks.length:Int) := by
  induction ks with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ok x (.head _)
    have := (point a b).1
    have := ih (fun y m => ok y (.tail _ m))
    simp only [total_cons,List.length_cons]
    omega

theorem classify (h : good u) (nl : 29 ≤ openCost u → score u ≤ 0)
    (p : 0 < score u) : tiny u ∨ medium u := by
  by_cases long : 29 ≤ openCost u
  · have := nl long;omega
  exact (holes h (by omega)).1 p

theorem scoreBound (h : ∀ u ∈ ks, b < score u → tiny u)
    (sep : separate ks) (bhi : b ≤ 3) :
    total score ks ≤ b*(ks.length:Int)+(3-b) := by
  have y := singleError (fun u => b-score u) ks sep (v:=3-b) (by omega) (by
    intro u m
    by_cases hit : b < score u
    · have t := h _ m hit
      refine ⟨?_,fun _ => t⟩
      unfold tiny at t
      omega
    · omega)
  have eq (ls : Strings) : total (fun u => b-score u) ls = b*(ls.length:Int) - total score ls := by
    induction ls with
    | nil => simp [total]
    | cons x xs ih => simp only [total_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one];omega
  rw [eq] at y
  omega
end Seven.Cost137.Six

end
