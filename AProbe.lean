import ASkip
namespace Seven.ALane
open Turbo ARoute

def enter (t : Book) (go : Step) (q : Rates) (m : Hint) (s : UInt32) (k : Nat) (u : Board) :=
  if k=1 then down1 t.unit t.cap go q s u m else
  if k=2 then down2 t.unit t.cap go q s u m else
  if k=3 then down3 t.unit t.cap go q s u m else
  if k=4 then down4 t.unit t.cap go q s u m else
  if k=5 then down5 t.unit t.cap go q s u m else
  if k=6 then fast6 t.unit t.cap go q s u m else
  u

def ordinary (go : Go) (q : Rates) : Act := fun k => go (next q k)
theorem quick (hk : k≤6) (mono : Increases s p) :
  enter t go p m s k u = descend t (hop go m p) p s k u := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact accelerated mono
theorem normal (hk : k≤6) :
  Turbo.down t.unit t.cap go p s k u = descend t (ordinary go p) p s k u := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def upper (q : Rates) (w : Nat) :=
  if w=1 then q.a else if w=2 then q.b else if w=3 then q.c else Turbo.top q w
def choose (w : Nat) (t : Book) (go : Step) (m : Hint) (s : UInt32) (u : Board) (v : Address) :=
  if w=1 then probe1 t go m s u v else
  if w=2 then probe2 t go m s u v else
  if w=3 then probe3 t go m s u v else
  if w=4 then probe4 t go m s u v else
  if w=5 then probe5 t go m s u v else
  if w=6 then probe6 t go m s u v else
  u
def stage0 (t : Book) (go : Step) (m : Hint) (q : Rates) (s : UInt32) (u : Board) (k w : Nat) :=
  if k=0 then u else if k=w then enter t go q m s k (change u q.cls k true)
  else if s+q.get k ≤ t.unit then u else enter t go q m s k (change u q.cls k true)

theorem choose_eq (hw : 1 ≤ w ∧ w≤6) :
    choose w t go m s u v =
    let q := t.dues.uget v.val v.property
    if s + upper q w ≤ t.unit then u
    else stage0 t go m q s u (min w (allowed u q.cls)) w := by
  have cases' : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [choose,probe1,probe2,probe3,probe4,probe5,probe6,upper,Turbo.top,Nat.reduceEqDiff,↓reduceIte]
    let q := t.dues.uget v.val v.property
    split
    · rfl
    unfold allowed
    by_cases h : u[q.cls.a.val]=true
    · unfold q at h;simp only [h,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,stage0]
    unfold q at h;simp only [h,Bool.false_eq_true,↓reduceIte]
    by_cases h : u[q.cls.b.val]=true
    · unfold q at h;simp only [h,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,stage0,enter,Nat.reduceEqDiff]
    unfold q at h;simp only [h,Bool.false_eq_true,↓reduceIte]
    by_cases h : u[q.cls.c.val]=true
    · unfold q at h;simp only [h,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,stage0,enter,Nat.reduceEqDiff]
    unfold q at h;simp only [h,Bool.false_eq_true,↓reduceIte]
    by_cases h : u[q.cls.d.val]=true
    · unfold q at h;simp only [h,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,stage0,enter,Nat.reduceEqDiff]
    unfold q at h;simp only [h,Bool.false_eq_true,↓reduceIte]
    by_cases h : (u[q.cls.e.val] || u[q.cls.f.val])=true <;> unfold q at h <;> simp only [h,Bool.false_eq_true,↓reduceIte,Nat.min_def,Nat.reduceLeDiff,stage0,enter,Nat.reduceEqDiff]

def slot (t : Book) (v : Address) := t.dues.uget v.val v.property

theorem optimize (hw : 1≤w ∧ w≤6) (mono : Increases s (slot t v)) :
   choose w t go m s u v =
    let q := slot t v
    if s+upper q w ≤ t.unit then u else launch t (hop go m q) q s u (min w (allowed u q.cls)) := by
  let q := slot t v
  let k := min w (allowed u q.cls)
  have kh : k≤6 := by unfold k;omega
  have ka : k≤allowed u q.cls := Nat.min_le_right _ _
  have one : stage0 t go m q s u k w = launch t (hop go m q) q s u k := by
    unfold stage0
    by_cases z : k=0
    · simp [z,launch,descend,change]
    rw [ite_eq_right z,quick kh mono]
    by_cases w0 : k=w
    · rw [ite_eq_left w0];rfl
    rw [ite_eq_right w0]
    by_cases h : s+q.get k≤t.unit
    · rw [ite_eq_left h,low h kh ka]
    · rw [ite_eq_right h];rfl
  rw [choose_eq hw]
  change (if s+upper q w ≤ t.unit then u else stage0 t go m q s u k w) = _
  rw [one]

theorem original (hw : 4≤w ∧ w≤6) :
   Turbo.probe w t go s u v =
    let q := slot t v
    if s+Turbo.top q w ≤ t.unit then u else launch t (ordinary go q) q s u (min w (allowed u q.cls)) := by
  let q := slot t v
  let k := min w (allowed u q.cls)
  have kh : k≤6 := by unfold k;omega
  have ka : k≤allowed u q.cls := Nat.min_le_right _ _
  have one : Turbo.handle t go q s u k w = launch t (ordinary go q) q s u k := by
    unfold Turbo.handle
    by_cases z : k=0
    · simp [z,launch,descend,change]
    rw [ite_eq_right z,normal kh]
    by_cases w0 : k=w
    · rw [ite_eq_left w0];rfl
    rw [ite_eq_right w0]
    by_cases h : s+q.get k≤t.unit
    · rw [ite_eq_left h,low h kh ka]
    · rw [ite_eq_right h];rfl
  rw [Turbo.probe_eq hw]
  change (if s+Turbo.top q w ≤ t.unit then u else Turbo.handle t go q s u k w) = _
  rw [one]

end Seven.ALane
