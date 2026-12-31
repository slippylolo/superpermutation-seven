import SevenPlus.Pure

namespace Seven.Cuts
open ClassTree

abbrev Strings := List (List V)

def extra (a b : V) := delta a b - 3
def charge (s : List V) : Int := openCost s + 1
def earning (s : List V) : Int := (s.length : Int) - 5*charge s
def score (s : List V) : Int := 4*earning s - charge s
def total (f : List V → Int) (ss : Strings) := (ss.map f).sum
def mass (s : List V) : Int := s.length
def good (s : List V) := s ≠ [] ∧ simple cls s ∧ cheap s

inductive Partition : List V → Strings → Prop where
  | last : good s → Partition s [s]
  | cut : good (x::xs) → 3 ≤ delta (finish x xs) y →
      Partition (y::ys) ss → Partition ((x::xs) ++ y::ys) ((x::xs)::ss)

theorem Partition.flatten (h : Partition p ss) : ss.flatten = p := by
  induction h <;> simp_all

theorem Partition.allGood (h : Partition p ss) : ∀ s ∈ ss, good s := by
  induction h <;> simp_all

theorem Partition.nonempty (h : Partition p ss) : ss ≠ [] := by
  cases h <;> simp

theorem pathJoin (f : V → V → Nat) (x y : V) (xs ys : List V) :
    path f ((x::xs) ++ y::ys) =
      path f (x::xs) + f (finish x xs) y + path f (y::ys) := by
  induction xs generalizing x with
  | nil => simp [path,finish]
  | cons z zs ih =>
    change f x z + path f ((z::zs) ++ y::ys) = _
    rw [ih]
    simp [path,finish,Nat.add_assoc]

private theorem noExtra (p : List V) (hc : cheap p) : path extra p = 0 := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h := hc.1
      rw [path,ih hc.2,extra]
      omega

theorem Partition.cost (h : Partition p ss) :
    openCost p = total charge ss - 1 + path extra p := by
  induction h with
  | last g => simp [total,charge,noExtra _ g.2.2]
  | cut g large _ ih =>
    simp only [total,List.map_cons,List.sum_cons,charge,openCost,
      pathJoin,List.length_append,noExtra _ g.2.2,extra] at ih ⊢
    omega

private theorem firstHeavy (x : V) (xs : List V) (h : ¬cheap (x::xs)) :
    ∃ ys z zs, xs = ys ++ z::zs ∧ cheap (x::ys) ∧ 3 ≤ delta (finish x ys) z := by
  induction xs generalizing x with
  | nil => exact False.elim (h trivial)
  | cons y xs ih =>
    by_cases hc : delta x y ≤ 2
    · obtain ⟨ys,z,zs,eq,c,b⟩ := ih y (fun hh => h ⟨hc,hh⟩)
      exact ⟨y::ys,z,zs,by simp [eq],⟨hc,c⟩,b⟩
    · exact ⟨[],y,xs,rfl,trivial,by simp only [finish]; omega⟩

theorem openPartition (p : List V) (ne : p ≠ []) (sp : simple cls p) :
    ∃ ss, Partition p ss := by
  by_cases c : cheap p
  · exact ⟨_,.last ⟨ne,sp,c⟩⟩
  cases p with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨ys,z,zs,eq,cp,b⟩ := firstHeavy x xs c
    rw [eq] at sp ⊢
    change simple cls ((x::ys) ++ z::zs) at sp
    rw [simple,List.map_append,List.nodup_append] at sp
    obtain ⟨ss,h⟩ := openPartition (z::zs) (by simp) sp.2.1
    exact ⟨_,.cut ⟨by simp,sp.1,cp⟩ b h⟩
termination_by p.length
decreasing_by simp_all; omega

theorem flatten_total (f : V → Int) (ss : Strings) :
    total (fun s => (s.map f).sum) ss = (ss.flatten.map f).sum := by
  induction ss <;> simp_all [total]

theorem total_mass (ss : Strings) : total mass ss = ss.flatten.length := by
  induction ss <;> simp_all [total,mass]

inductive Rot (w : List V) : List V → Prop where
  | zero : Rot w w
  | step : Rot w (x::y::ys) → Rot w (y::(ys++[x]))

theorem Rot.perm (r : Rot w p) : p.Perm w := by
  induction r with
  | zero => exact .refl _
  | @step x y ys _ ih =>
    apply List.Perm.trans _ ih
    change ((y::ys)++[x]).Perm (x::y::ys)
    simpa using (List.perm_middle (a := x) (l₁ := y::ys) (l₂ := []))

private theorem viaLast (f : V → V → Nat) (x y z : V) (ws : List V) :
    via f x (ws ++ [y]) z = via f x ws y + f y z := by
  induction ws generalizing x <;> simp_all [via,Nat.add_assoc]

theorem Rot.weight (r : Rot w p) (f : V → V → Nat) : tour f p = tour f w := by
  induction r with
  | zero => rfl
  | step _ ih => rw [← ih]; simp only [tour,via,viaLast,Nat.add_comm]

theorem Rot.cost (r : Rot w p) : cycleCost p = cycleCost w := by
  simp [cycleCost,r.weight,r.perm.length_eq]

def light (w : List V) (m : Nat) :=
  ∀ x xs, Rot w (x::xs) → delta (finish x xs) x ≤ m

private theorem prefixBound (h : light w m) (x : V) (xs tail : List V)
    (r : Rot w (x::(xs++tail))) :
    (m ≤ 2 → cheap (x::xs)) ∧ (m ≤ 1 → path delta (x::xs) ≤ xs.length) := by
  induction xs generalizing x tail with
  | nil => simp [cheap,path]
  | cons y ys ih =>
    have rr : Rot w (y::((ys++tail)++[x])) := .step r
    have first := h _ _ rr
    rw [finish_last] at first
    rw [List.append_assoc] at rr
    obtain ⟨a,b⟩ := ih _ _ rr
    constructor
    · intro hm
      exact ⟨by omega,a hm⟩
    · intro hm
      have := b hm
      simp only [path,List.length_cons]
      omega

theorem light_cheap (h : light w 2) (r : Rot w (x::xs)) : cheap (x::xs) :=
  (prefixBound h x xs [] (by simpa using r)).1 (by decide)

theorem light_one (h : light w 1) : cycleCost w ≤ 1 := by
  cases w with
  | nil => simp [cycleCost,tour]
  | cons x xs =>
    have b := (prefixBound h x xs [] (by simpa using Rot.zero (w := x::xs))).2 (by decide)
    have c := h x xs .zero
    simp only [cycleCost,tour,via_cost,links_cost,List.length_cons]
    omega

private theorem pick (h : ¬light w m) :
    ∃ x xs, Rot w (x::xs) ∧ m < delta (finish x xs) x := by
  apply Classical.byContradiction
  intro no
  apply h
  intro x xs r
  by_cases le : delta (finish x xs) x ≤ m
  · exact le
  · exact False.elim (no ⟨x,xs,r,by omega⟩)

inductive CyclePartition (w : List V) : Strings → Prop where
  | heavy : Rot w (x::xs) → 3 ≤ delta (finish x xs) x →
      Partition (x::xs) ss → CyclePartition w ss
  | light : Rot w (x::xs) → light w 2 → delta (finish x xs) x = 2 →
      good (x::xs) → CyclePartition w [x::xs]

theorem cyclePartition (w : List V) (sp : simple cls w) (len : 2 ≤ w.length)
    (np : cycleCost w ≠ 1) : ∃ ss, CyclePartition w ss := by
  by_cases low : light w 2
  · have n1 : ¬light w 1 := by
      intro h
      have := light_one h
      have := (pureSize w sp len).1
      omega
    obtain ⟨x,xs,r,b⟩ := pick n1
    have top := low x xs r
    exact ⟨_,.light r low (by omega)
      ⟨by simp,(r.perm.map cls).nodup_iff.mpr sp, light_cheap low r⟩⟩
  · obtain ⟨x,xs,r,b⟩ := pick low
    obtain ⟨ss,h⟩ := openPartition _ (by simp) ((r.perm.map cls).nodup_iff.mpr sp)
    exact ⟨ss,.heavy r b h⟩

theorem CyclePartition.perm (h : CyclePartition w ss) : ss.flatten.Perm w := by
  cases h with
  | heavy r _ p => rw [p.flatten]; exact r.perm
  | light r _ _ _ => simpa using r.perm

theorem CyclePartition.allGood (h : CyclePartition w ss) : ∀ s ∈ ss, good s := by
  cases h with
  | heavy _ _ p => exact p.allGood
  | light _ _ _ g => simpa

theorem CyclePartition.nonempty (h : CyclePartition w ss) : ss ≠ [] := by
  cases h with
  | heavy _ _ p => exact p.nonempty
  | light => simp

noncomputable def surcharge (w : List V) : Int := by
  classical
  exact if light w 2 then 0 else 1

theorem CyclePartition.cost (h : CyclePartition w ss) :
    cycleCost w = total charge ss + tour extra w + surcharge w := by
  unfold surcharge
  cases h with
  | @heavy x xs _ r b p =>
    have nh : ¬Cuts.light w 2 := by intro h; have := h _ _ r; omega
    rw [ite_eq_right nh,←r.weight extra,←r.cost]
    have := p.cost
    simp only [cycleCost,openCost,tour,via_cost,links_cost,extra] at *
    omega
  | @light x xs r low eq g =>
    rw [ite_eq_left low,←r.weight extra,←r.cost]
    simp [cycleCost,openCost,tour,via_cost,links_cost,extra,noExtra _ g.2.2,eq,total,charge]
    omega
