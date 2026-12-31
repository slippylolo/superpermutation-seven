import AGuide
namespace Seven.ALane
open ARoute Turbo

def call (go : Step) (r : Phase) (v : Nav) (u : Board) (s : UInt32) :=
  if r=.stop then u else go r v u s

def answers (t : Book) (go : Step) (slow : Go) :=
  ∀ r v u s, s≤t.cap → admitted t u v r →
    agrees u (call go r v u s) (slow v u s)
structure Prepared (t : Book) (go : Step) (slow : Go) (s : UInt32) : Prop where
  shapes : checked=true
  stable : Stable t
  legal : Legal t
  small : s≤t.cap
  valid : answers t go slow

theorem permit (pr : Prepared t go slow s) (hu : holds u (need i m)) :
    Ready t (hop go m (slot t i)) (ordinary slow (slot t i)) (slot t i) u := by
  intro k lo hi y b
  exact pr.valid _ _ _ _ b (pass pr.shapes pr.stable hu lo hi)

def pledged (t : Book) (slow : Go) (s : UInt32) (u : Board) (o : Op) :=
  ∀ n, 4≤n → n≤6 → n≤o.full → Turbo.probe n t slow s u o.idx=u

theorem cover (pr : Prepared t go slow s) (p : permission t u o)
    (h : ok (choose o.width t go o.mark s u o.idx)) :
    choose o.width t go o.mark s u o.idx=u ∧ pledged t slow s u o := by
  let q := slot t o.idx
  let k := min o.width (allowed u q.cls)
  obtain ⟨hi,le,need'⟩ := p
  have jbound (n : Nat) (l : n≤o.full) : min n (allowed u q.cls) ≤ k := by
    change min o.full (allowed u q.cls) ≤ o.width at le
    unfold k;omega
  have ka : k≤allowed u q.cls := Nat.min_le_right _ _
  have kw : k≤o.width := Nat.min_le_left _ _
  have kh : k≤6 := by omega
  by_cases zero : o.width=0
  · refine ⟨by simp [choose,zero],?_⟩
    intro n lo nh len
    have b := jbound n len
    have z : min n (allowed u (slot t o.idx).cls) = 0 := by
      change min n (allowed u q.cls) = 0;omega
    simp only [original ⟨lo,nh⟩,z]
    split <;> rfl
  have lo : 1≤o.width := by omega
  let f := hop go o.mark q
  let g := ordinary slow q
  obtain ⟨mono,shield⟩ := pr.legal o.idx s pr.small
  have act : choose o.width t go o.mark s u o.idx =
    if s+upper q o.width≤t.unit then u else launch t f q s u k := optimize ⟨lo,hi⟩ mono
  rw [act] at h ⊢
  by_cases skip : s+upper q o.width ≤t.unit
  · rw [ite_eq_left skip]
    refine ⟨rfl,?_⟩
    intro n lo' nh len
    rw [original ⟨lo',nh⟩]
    change (if s+Turbo.top q n≤t.unit then u else launch t g q s u (min n (allowed u q.cls)))=u
    split
    · rfl
    · next big =>
        have short := shield _ _ _ lo hi lo' nh kw skip big
        exact skipped mono short kh (Nat.min_le_right _ _) (jbound n len)
  rw [ite_eq_right skip] at h ⊢
  have ok := launch_ok (permit pr need') (distinct pr.shapes pr.stable o.idx) mono kh ka h
  refine ⟨ok.1,?_⟩
  intro n lo' nh len
  rw [original ⟨lo',nh⟩]
  change (if s+Turbo.top q n≤t.unit then u else launch t g q s u (min n (allowed u q.cls)))=u
  split
  · rfl
  · exact ok.2 _ (jbound n len)
end Seven.ALane
