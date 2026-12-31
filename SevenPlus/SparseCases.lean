import SevenPlus.CycleProfile
namespace Seven.Cuts.Early

def singleSparse (ks : Strings) (s : Int) (u : List V) :=
    u ∈ ks ∧ 2 ≤ score u ∧ 18 ≤ openCost u ∧ charge u ≤ 109 ∧
    s ≤ score u + ((ks.length:Int)-1) * max 3 (score u) - 7

def pairSparse (ks : Strings) (s : Int) (u v : List V) :=
    positivePair ks u v ∧ tiny u ∧ tiny v ∧
    s ≤ score u + score v + ((ks.length:Int)-2)*3-7

def oneSparse (ks : Strings) (s : Int) (u : List V) :=
    u ∈ ks ∧ score u = 1 ∧ (openCost u=18 ∨ openCost u=22) ∧
    5 ≤ ks.length ∧ s ≤ (ks.length:Int)-5

def sparseObstruction (ks : Strings) (s : Int) :=
    (∃ u, singleSparse ks s u) ∨
    (∃ u v, pairSparse ks s u v) ∨ (∃ u, oneSparse ks s u)

private theorem selectSparse (ks : Strings) (m : u ∈ ks) (high : 7+s ≤ total score ks)
    (budget : total charge ks ≤ 109) (valid : ∀ x ∈ ks, good x)
    (cap : ∀ x ∈ ks, score x ≤ max 3 (score u))
    (pos : 2 ≤ score u) (med : 18 ≤ openCost u) : singleSparse ks s u := by
  obtain ⟨a,b,split⟩ := List.append_of_mem m
  have eq : ks.Perm ([u]++(a++b)) := by rw [split];exact List.perm_middle
  have k := (allowance ks [u] (a++b) eq (s:=s+4) (by omega)
    (fun w mem => cap w (eq.mem_iff.mpr (List.mem_append_right _ mem)))).1
  have base : total score [u] = score u := by simp [total]
  have ch := (feasible ks valid).2 u m
  rw [base,List.length_singleton] at k
  simp only [Int.natCast_one] at k
  exact ⟨m,pos,med,by omega,by omega⟩

private theorem twoSparse (ks : Strings) (high : 7+s ≤ total score ks)
    (cap : ∀ u ∈ ks, 2 ≤ score u → tiny u)
    (up : ∀ u ∈ ks, score u ≤ 3)
    (pair : positivePair ks u v) (left : 2 ≤ score u) (right : 2 ≤ score v) :
    pairSparse ks s u v := by
  obtain ⟨rest,k⟩ := pair.2.2
  have u' := cap u (k.mem_iff.mpr (by simp)) left
  have v' := cap v (k.mem_iff.mpr (by simp)) right
  have bd := (allowance ks [u,v] rest k (s:=s+4) (by omega)
    (fun w m => up w (k.mem_iff.mpr (by simp [m])))).1
  have z : total score [u,v] = score u + score v := by simp [total]
  rw [z] at bd
  exact ⟨pair,u',v',by simp at bd;omega⟩

private theorem accumulate (ks : Strings) (f : List V → Int)
    (a k : Int) (pos : 0 ≤ k)
    (single : ∀ x ∈ ks, a*score x ≤ f x + (if 2 ≤ score x then k else 0))
    (none : ∀ u v, positivePair ks u v → 2 ≤ score u → 2 ≤ score v → False) :
    a*total score ks ≤ total f ks + k := by
  induction ks with
  | nil => simp [total,pos]
  | cons u xs ih =>
    have x := single u (.head _)
    have rest := fun v m => single v (.tail _ m)
    rw [total_cons,total_cons,Int.mul_add]
    by_cases hit : 2 ≤ score u
    · rw [ite_eq_left hit] at x
      have all : ∀ v ∈ xs, a*score v ≤ f v := by
        intro v m
        have y := rest v m
        by_cases other : 2 ≤ score v
        · obtain ⟨l,r,e⟩ := List.append_of_mem m
          have pm : (u::xs).Perm (u::v::(l++r)) := by
            rw [e];exact (List.perm_middle).cons u
          exact False.elim (none u v ⟨by omega,by omega,l++r,pm⟩ hit other)
        rw [ite_eq_right other] at y
        omega
      have scale : ∀ t : Strings, (∀ v ∈ t, a*score v ≤ f v) →
            a*total score t ≤ total f t := by
        intro t ok
        induction t with
        | nil => simp [total]
        | cons w ws ih =>
          have := ok w (.head _)
          have := ih (fun v m => ok v (.tail _ m))
          rw [total_cons,total_cons,Int.mul_add]
          omega
      have := scale xs all
      omega
    · rw [ite_eq_right hit] at x
      have tail := ih rest (by
        rintro v w ⟨one,two,tl,perm⟩
        have both : (u::xs).Perm (v::w::u::tl) :=
          (perm.cons _).trans ((List.Perm.swap ..).trans ((List.Perm.swap ..).cons _))
        exact none v w ⟨one,two,u::tl,both⟩)
      omega

private theorem ones (ks : Strings) : total (fun _ => 1) ks = ks.length := by
  induction ks with
  | nil => rfl
  | cons u us ih => rw [total_cons,ih];simp;omega

theorem sparseCases (ks : Strings) (valid : ∀ u ∈ ks, good u)
    (budget : total charge ks ≤ 109) (sp : 0 ≤ s) (high : 7+s ≤ total score ks) :
    sparseObstruction ks s := by
  by_cases singular : ∃ u, singleSparse ks s u
  · exact .inl singular
  have types (w : List V) (m : w ∈ ks) (yes : 2 ≤ score w) (lo : openCost w ≤ 17) :
      tiny w := (shortProfiles (valid w m) (by omega)).2.2.2 lo (by omega)
  have cap (v : List V) (m : v ∈ ks) : score v ≤ 3 := by
    by_cases lo : score v ≤ 3
    · exact lo
    obtain ⟨u,mem,mx,_⟩ := selectMax ks (by intro e;simp [e] at m)
    have top := mx v m
    have med : 18 ≤ openCost u := by
      by_cases l : openCost u ≤ 17
      · have h := types u mem (by omega) l
        unfold tiny at h
        omega
      · omega
    have test := selectSparse ks mem high budget valid
      (fun y k => Int.le_trans (mx y k) (Int.le_max_right ..)) (by omega) med
    exact False.elim (singular ⟨u,test⟩)
  have small (w : List V) (m : w ∈ ks) (yes : 2 ≤ score w) : tiny w := by
    by_cases t : openCost w ≤ 17
    · exact types w m yes t
    have test := selectSparse ks m high budget valid
      (fun y k => Int.le_trans (cap y k) (Int.le_max_left ..)) yes (by omega)
    exact False.elim (singular ⟨w,test⟩)
  by_cases pair : ∃ u v, pairSparse ks s u v
  · exact .inr (.inl pair)
  have none : ∀ u v, positivePair ks u v → 2 ≤ score u → 2 ≤ score v → False :=
    fun u v both left right => pair ⟨u,v,twoSparse ks high small cap both left right⟩
  have count := accumulate ks (fun _ => 1) 1 2 (by omega) (by
    intro u m
    have := cap u m
    split <;> omega) none
  rw [ones] at count
  by_cases scarce : ∃ u, oneSparse ks s u
  · exact .inr (.inr scarce)
  have step := accumulate ks charge 27 64 (by omega) (by
    intro u m
    split
    · rename_i big
      have k := small u m big
      unfold tiny at k
      unfold charge;omega
    · rename_i one
      by_cases h : score u = 1
      · have z : 18 ≤ openCost u := by
          by_cases less : openCost u ≤ 17
          · have := (shortProfiles (valid u m) (by omega)).2.2.2 less (by omega)
            omega
          · omega
        have eq : 4*earning u - openCost u - 1 = 1 := by unfold score charge at h;omega
        by_cases cheap : openCost u < 26
        · have e : openCost u=18 ∨ openCost u=22 := by omega
          exact False.elim (scarce ⟨u,m,h,e,by omega,by omega⟩)
        · unfold charge;omega
      · obtain ⟨n,c,_⟩ := cheapBounds u (valid u m).1 (valid u m).2.1 (valid u m).2.2
        unfold charge;omega) none
  omega

end Seven.Cuts.Early
