import DuetCheck

namespace Seven.PositiveBridge.Second

structure Page where
  start : Nat
  count : Nat
  src : String

def tests (f : Triple → Bool) (groups : Array Group) (codec : Decoder) (p : Page) :=
  (read groups codec p.start p.count p.src).all f

def includes (i : Nat) (p : Page) := decide (p.start ≤ i ∧ i < p.start+p.count)

def covers (gs : Array Group) (ps : List Page) :=
  (List.range gs.size).all fun i => ps.any (includes i)

theorem combine (cov : covers gs ps = true)
    (cheap : ps.all (tests quick gs codec) = true)
    (extra : ∀ p ∈ ps, ∀ d ∈ read gs codec p.start p.count p.src, ArmAndRoute d) :
    PaidGroups gs := by
  apply groupPaid gs rfl
  intro i g _ hi mem
  obtain ⟨p,hp,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp cov i (List.mem_range.mpr hi))
  obtain ⟨low,up⟩ := of_decide_eq_true yes
  obtain ⟨d,hd,eq⟩ := located (x:=codec) (src:=p.src) low up mem
  have step := List.all_eq_true.mp (List.all_eq_true.mp cheap p hp) d hd
  rw [quick_ok] at step
  exact ⟨d,eq,step,extra p hp d hd⟩

theorem combineChecked (cov : covers gs ps = true)
    (cheap : ps.all (tests quick gs codec) = true)
    (extra : ps.all (tests f gs codec) = true)
    (sound : ∀ d, f d = true → ArmAndRoute d) : PaidGroups gs :=
  combine cov cheap (fun p hp d hd => sound d
    (List.all_eq_true.mp (List.all_eq_true.mp extra p hp) d hd))

end Seven.PositiveBridge.Second
