import SevenPlus.TreeSound
namespace Beginnings.Scopes

theorem stream (keep : Choice) (job : Program) (n : Nat) (s : State)
    (h : List Row) (v : Result) :
    review keep job n s h v = (frames n s h).foldl (work keep job) v := by
  induction n generalizing s h v with
  | zero => rfl
  | succ n ih => simp only [review,frames,List.foldl_flatMap,ih]

def entries (keep : Choice) (job : Program) : Nat → List Frame → List Scope
  | _, [] => []
  | i, x::xs =>
    let more := entries keep job (i+1) xs
    if keep i then (tasks 120 (job i x.2.last) x.1) ++ more else more

def obligations (keep : Choice) (job : Program) :=
  entries keep job 0 (frames 19 root [fixed])

structure Target (a : Frame) (t : List Row) (z : State) : Prop where
  hasTrace : Trace a.2 t z
  score : 38 + fiveCount a.1 + fiveCount t ≤ z.score
  cost : 31 ≤ 20+t.length+z.heavy
  ok : ∀ u : List Row, u.IsPrefix (a.1.reverse ++ t) → guard u = true

theorem scans (keep extra : Choice) (job : Program) (l : List Frame) (v w : Result)
    (same : v.pos = w.pos)
    (cold : (l.foldl (inspect keep extra) v).passed = true)
    (hot : (l.foldl (work keep job) w).passed = true) :
    v.passed = true ∧ w.passed = true ∧
    w.count + (entries keep job w.pos l).length = (l.foldl (work keep job) w).count ∧
    ∀ a ∈ l, ∀ t z, Target a t z →
      ∃ c ∈ entries keep job w.pos l, c.applies (a.1.reverse ++ t) := by
  induction l generalizing v w with
  | nil => simp_all [entries]
  | cons x l ih =>
    let v' := inspect keep extra v x
    let w' := work keep job w x
    have a : v'.pos = v.pos+1 := by unfold v' inspect;split <;> rfl
    have b : w'.pos = w.pos+1 := by unfold w' work;split <;> rfl
    obtain ⟨p,q,n,rest⟩ := ih v' w' (by omega) cold hot
    rw [b] at n rest
    simp only [List.foldl_cons,entries]
    change _ ∧ _ ∧ _ = (l.foldl (work keep job) w').count ∧ _
    by_cases k : keep w.pos = true
    · have P : v.passed = true := by simpa [v',inspect,same,k] using p
      have Q : w.passed = true ∧
          check 120 (job w.pos x.2.last) x.2 20 (fiveCount x.1) x.1 = true := by
        simpa only [w',work,k,↓reduceIte,Bool.and_eq_true] using q
      have f : w'.count = w.count + count 120 (job w.pos x.2.last) :=
        by simp only [w',work,k,↓reduceIte]
      simp only [k,↓reduceIte,List.length_append,count_eq]
      refine ⟨P,Q.1,by omega,?_⟩
      intro u hu t z ht
      cases List.mem_cons.mp hu with
      | inl e =>
        subst u
        obtain ⟨c,m,r⟩ := available _ _ _ _ _ _ _ _ ht.hasTrace ht.score ht.cost ht.ok Q.2
        exact ⟨c,List.mem_append.mpr (.inl m),r⟩
      | inr mem =>
        obtain ⟨c,m,r⟩ := rest u mem t z ht
        exact ⟨c,List.mem_append.mpr (.inr m),r⟩
    · have Q : w.passed = true := by simpa [w',work,k] using q
      have P : v.passed = true ∧ possible (extra w.pos) 117 20 x.2 x.1 = false := by
        simpa only [v',inspect,same,k,Bool.false_eq_true,↓reduceIte,
           Bool.and_eq_true,Bool.not_eq_true'] using p
      have f : w'.count = w.count := by simp [w',work,k]
      simp only [k,Bool.false_eq_true,↓reduceIte]
      refine ⟨P.1,Q,by omega,?_⟩
      intro u hu t z ht
      cases List.mem_cons.mp hu with
      | inl e =>
        subst u
        have s := ht.score
        have h := possible_true (extra w.pos) 117 20 x.2 z x.1 t ht.hasTrace
          (by omega) ht.cost ht.ok
        rw [P.2] at h
        cases h
      | inr mem => exact rest u mem t z ht

theorem captures (keep extra : Choice) (job : Program) (n : Nat)
    (selection : survey keep extra = ⟨161706,61087,true⟩)
    (visited : report keep job = ⟨161706,n,true⟩) :
    (obligations keep job).length = n ∧
    ∀ t z, 19 ≤ t.length → Trace root t z →
      38 + fiveCount t ≤ z.score → 31 ≤ 1+t.length+z.heavy →
      (∀ u : List Row, u.IsPrefix (fixed::t) → guard u = true) →
      ∃ c ∈ obligations keep job, c.applies (fixed::t) := by
  rw [survey,sweep_frames] at selection
  rw [report,stream] at visited
  obtain ⟨_,_,len,find⟩ := scans keep extra job (frames 19 root [fixed])
    ⟨0,0,true⟩ ⟨0,0,true⟩ rfl (by rw [selection]) (by rw [visited])
  rw [visited] at len
  refine ⟨by simpa [obligations] using len,?_⟩
  intro t z tk tr w c hg
  obtain ⟨a,m,part,rest⟩ := trace_frame tr 19 [fixed] tk
  have joined : a.1.reverse ++ t.drop 19 = fixed::t := by
    change label a ++ t.drop 19 = _
    rw [part]; simp
  have same : fiveCount a.1 + fiveCount (t.drop 19) = fiveCount t := by
    have e := congrArg fiveCount joined
    simpa [fiveCount,List.filter_append,List.filter_reverse,fixed] using e
  have h : Target a (t.drop 19) z :=
    ⟨rest,by omega,by simp;omega,by rw [joined]; exact hg⟩
  obtain ⟨claim,found,yes⟩ := find a m _ _ h
  exact ⟨claim,found,by rwa [joined] at yes⟩

end Beginnings.Scopes
