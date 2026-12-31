import SevenPlus.Early

namespace Seven.Cuts.Early

def window (t m : Nat) (x j s : Int) (large : Prop) :=
   (m < t ∧ s ≤ x + ((t:Int)-m-1)*j-3) ∨
   (4 ≤ t ∧ s ≤ x + ((t:Int)-m)*j-3 ∧ (t=4 → large))

theorem selected (xs ys rest : Strings) (s j : Int) (large : Prop)
    (perm : xs.Perm (ys++rest)) (h : 3+s ≤ total score xs)
    (hi : ∀ u ∈ rest, score u ≤ j) (pos : ∀ u ∈ ys, 0 < score u)
    (all : (∀ u ∈ xs, 0 < score u) → 4 ≤ xs.length ∧ (xs.length=4 → large)) :
    window xs.length ys.length (total score ys) j s large := by
  obtain ⟨x,y⟩ := allowance xs ys rest perm h hi
  by_cases exc : ∃ u ∈ rest, score u ≤ 0
  · have e := perm.length_eq
    rw [List.length_append] at e
    have gt : 0 < rest.length := by
      obtain ⟨u,m,_⟩ := exc
      cases rest <;> simp_all
    exact .inl ⟨by omega,y exc⟩
  · have yes : ∀ u ∈ xs, 0 < score u := by
      intro u m
      rcases List.mem_append.mp (perm.mem_iff.mp m) with a|b
      · exact pos u a
      · by_cases z : 0 < score u
        · exact z
        · exact False.elim (exc ⟨u,b,by omega⟩)
    obtain ⟨t,four⟩ := all yes
    exact .inr ⟨t,x,four⟩

def singleTest (xs : Strings) (s : Int) (u : List V) :=
  u ∈ xs ∧ 0 < score u ∧ 18 ≤ openCost u ∧ openCost u ≤ 28 ∧
    window xs.length 1 (score u) (max 3 (score u)) s (21 ≤ openCost u)

private theorem singletonOK (xs : Strings) (s : Int) (h : 3+s ≤ total score xs)
    (u : List V) (mem : u ∈ xs) (yes : 0 < score u)
    (small : 18 ≤ openCost u ∧ openCost u ≤ 28)
    (hi : ∀ v ∈ xs, score v ≤ max 3 (score u))
    (four : (∀ v ∈ xs, 0 < score v) →
      4 ≤ xs.length ∧ (xs.length=4 → 21 ≤ openCost u)) :
    singleTest xs s u := by
  obtain ⟨a,b,e⟩ := List.append_of_mem mem
  have perm : xs.Perm ([u]++(a++b)) := by rw [e]; exact List.perm_middle
  refine ⟨mem,yes,small.1,small.2,?_⟩
  have k := selected xs [u] (a++b) s (max 3 (score u)) _ perm h
    (fun v m => hi v (perm.mem_iff.mpr (List.mem_append_right _ m)))
    (by simpa using yes) four
  simpa [total] using k

theorem middle (xs : Strings) (goodAll : ∀ u ∈ xs, good u)
    (earn : 35 ≤ total earning xs) (high : 3+s ≤ total score xs)
    (cap : ∀ u ∈ xs, 0 < score u → openCost u ≤ 28)
    (none : ∀ u, ¬ singleTest xs s u) :
    ∀ u ∈ xs, 0 < score u →
      (openCost u = 13 ∧ score u = 2) ∨ (openCost u = 16 ∧ score u = 3) := by
  have prof := fun u m pos => shortProfiles (goodAll u m) (cap u m pos)
  have fp (all : ∀ u ∈ xs, 0 < score u) :=
    allPositive xs goodAll earn (fun u m => cap u m (all u m))
  have small : ∀ v ∈ xs, score v ≤ 3 := by
    intro v hm
    by_cases le : score v ≤ 3
    · exact le
    have ne : xs ≠ [] := by intro e; simp [e] at hm
    obtain ⟨u,m,mx,tie⟩ := selectMax xs ne
    have k := mx v hm
    have pos : 0 < score u := by omega
    have a := prof u m pos
    have lo : 18 ≤ openCost u := by
      by_cases t : 17 < openCost u
      · omega
      have p := a.2.2.2 (by omega) pos
      omega
    exact False.elim (none u (singletonOK xs s high u m pos ⟨lo,cap u m pos⟩
      (fun y k => Int.le_trans (mx y k) (Int.le_max_right ..))
      (fun all => ⟨(fp all).1,fun four => tie ((fp all).2 four) (fun b => (a.2.1 b).2)⟩)))
  intro u m pos
  have a := prof u m pos
  by_cases le : openCost u ≤ 17
  · exact a.2.2.2 le pos
  apply False.elim
  apply none u
  apply singletonOK xs s high u m pos ⟨by omega,cap u m pos⟩
    (fun y k => Int.le_trans (small y k) (Int.le_max_left ..))
  intro all
  refine ⟨(fp all).1,?_⟩
  intro four
  obtain ⟨v,mv,_,hi⟩ := (fp all).2 four
  have := small v mv
  omega

end Seven.Cuts.Early
