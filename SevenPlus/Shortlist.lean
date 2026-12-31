import SevenPlus.Survey
import SevenPlus.TerminalTrace
namespace Beginnings

theorem possible_true (useGuard : Bool) (n size : Nat) (s z : State)
    (hist t : List Row) (tr : Trace s t z) (score : 38 ≤ z.score)
    (cost : 31 ≤ size+t.length+z.heavy)
    (hg : ∀ xs : List Row, xs.IsPrefix (hist.reverse ++ t) → guard xs = true) :
    possible useGuard n size s hist = true := by
  induction n generalizing s size hist t with
  | zero => rfl
  | succ n ih =>
    have h := hg hist.reverse (List.prefix_append ..)
    rw [possible, h]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rename_i notStop
      cases tr with
      | done => simp at cost; omega
      | @more _ d r u _ mem path =>
        apply List.any_eq_true.mpr
        refine ⟨(d,r), mem, ih _ _ (r::hist) u path (by simp at cost; omega) ?_⟩
        simpa [List.append_assoc] using hg

def frames : Nat → State → List Row → List Frame
  | 0,s,hist => [(hist,s)]
  | k+1,s,hist => (children s).flatMap fun e =>
      frames k (advance s e.1 e.2) (e.2::hist)

def label (a : Frame) := a.1.reverse

theorem labels (k : Nat) (s : State) (hist : List Row) :
    (frames k s hist).map label = (paths k s).map (hist.reverse ++ ·) := by
  induction k generalizing s hist with
  | zero => simp [frames,paths,label]
  | succ k ih =>
    simp [frames,paths,List.map_flatMap,ih,List.map_map,Function.comp_def,List.append_assoc]

theorem sweep_frames (keep extra : Choice) (k : Nat) (s : State) (hist : List Row) (a : Result) :
    sweep keep extra k s hist a = (frames k s hist).foldl (inspect keep extra) a := by
  induction k generalizing s hist a with
  | zero => rfl
  | succ k ih => simp only [sweep,frames,List.foldl_flatMap,ih]

theorem trace_frame (tr : Trace s t z) (k : Nat) (hist : List Row) (hk : k ≤ t.length) :
    ∃ a ∈ frames k s hist, label a = hist.reverse ++ t.take k ∧ Trace a.2 (t.drop k) z := by
  induction k generalizing s t hist with
  | zero => exact ⟨(hist,s),by simp [frames],by simp [label],tr⟩
  | succ k ih =>
    cases tr with
    | done => simp at hk
    | @more _ d r u _ mem path =>
      obtain ⟨a,ha,first,last⟩ := ih path (r::hist) (by simp at hk; omega)
      exact ⟨a,List.mem_flatMap.mpr ⟨(d,r),mem,ha⟩,by simpa [List.append_assoc] using first,last⟩

def select (keep : Choice) : Nat → List (List Row) → List (List Row)
  | _, [] => []
  | i, a::l =>
      let t := select keep (i+1) l
      if keep i then a::t else t

theorem subseq (keep : Choice) (i : Nat) (l : List (List Row)) :
    (select keep i l).Sublist l := by
  induction l generalizing i with
  | nil => simp [select]
  | cons a l ih =>
    simp only [select]; split
    · exact (ih _).cons_cons a
    · exact (ih _).cons a

theorem soundFold (keep extra : Choice) (l : List Frame) (v : Result)
    (ok : (l.foldl (inspect keep extra) v).passed = true) :
    v.passed = true ∧
    v.count + (select keep v.pos (l.map label)).length =
      (l.foldl (inspect keep extra) v).count ∧
    ∀ a ∈ l, (∀ test, possible test 117 20 a.2 a.1 = true) →
      label a ∈ select keep v.pos (l.map label) := by
  induction l generalizing v with
  | nil => simp_all [select]
  | cons a l ih =>
    let v' := inspect keep extra v a
    change (l.foldl (inspect keep extra) v').passed = true at ok
    obtain ⟨passed,count,mem⟩ := ih v' ok
    have pos : v'.pos = v.pos+1 := by unfold v' inspect; split <;> rfl
    rw [pos] at count mem
    simp only [List.foldl_cons, List.map_cons, select]
    change v.passed = true ∧ _ = (l.foldl (inspect keep extra) v').count ∧ _
    by_cases h : keep v.pos = true
    · simp only [h, ↓reduceIte,List.length_cons]
      have c : v'.count = v.count+1 := by simp [v',inspect,h]
      refine ⟨by simpa [v',inspect,h] using passed, by omega,?_⟩
      intro u hu possibleU
      cases List.mem_cons.mp hu with
      | inl e => simp [e]
      | inr m => exact List.mem_cons_of_mem _ (mem u m possibleU)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have c : v'.count = v.count := by simp [v',inspect,h]
      have pair : v.passed = true ∧ possible (extra v.pos) 117 20 a.2 a.1 = false := by
        simpa only [v',inspect,h,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Bool.not_eq_true'] using passed
      refine ⟨pair.1,by omega,?_⟩
      intro u hu possibleU
      cases List.mem_cons.mp hu with
      | inl e =>
        subst u
        have := possibleU (extra v.pos)
        rw [pair.2] at this
        cases this
      | inr m => exact mem u m possibleU

def shortlist (keep : Choice) := select keep 0 catalogue

theorem allLabels : (frames 19 root [fixed]).map label = catalogue := by
  rw [labels]
  rfl

theorem shortlisted (keep extra : Choice) (n : Nat)
    (checked : survey keep extra = ⟨161706,n,true⟩) :
    (shortlist keep).length = n ∧ (shortlist keep).Sublist catalogue ∧
    ∀ t z, 19 ≤ t.length → Trace root t z →
      38 ≤ z.score → 31 ≤ 1+t.length+z.heavy →
      (∀ u : List Row, u.IsPrefix (fixed::t) → guard u = true) →
      (fixed::t).take 20 ∈ shortlist keep := by
  rw [survey,sweep_frames] at checked
  have ok : ((frames 19 root [fixed]).foldl (inspect keep extra) ⟨0,0,true⟩).passed = true := by
    rw [checked]
  obtain ⟨_,len,find⟩ := soundFold keep extra _ _ ok
  rw [checked,allLabels] at len
  rw [allLabels] at find
  refine ⟨by simpa [shortlist] using len,subseq ..,?_⟩
  intro t z tk tr w c hg
  obtain ⟨a,m,part,rest⟩ := trace_frame tr 19 [fixed] tk
  have partEq : label a = (fixed::t).take 20 := by simpa using part
  rw [← partEq]
  apply find a m
  intro test
  have joined : a.1.reverse ++ t.drop 19 = fixed::t := by
    change label a ++ t.drop 19 = _
    rw [part]; simp
  exact possible_true test _ _ _ _ _ _ rest w (by simp; omega) (by rw [joined]; exact hg)

end Beginnings
