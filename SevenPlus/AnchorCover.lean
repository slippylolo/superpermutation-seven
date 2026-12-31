import SevenPlus.DFS
namespace Fast.Anchor

abbrev Seeds := List (List Row)
abbrev Branch := Nat → Nat → Nat → List Row → Bool

def force (n : Nat) (f : Nat → Bool) :=
  match n with
  | 0 => f 0
  | j+1 => f (j+1)

@[simp] theorem forced (n : Nat) (f : Nat → Bool) : force n f = f n := by
  cases n <;> rfl

def step (t : Table) (anchors : Seeds) (go : Branch)
    (v used d : Nat) (acc : List Row) (k : Nat) :=
  let row := (v,k)
  let x := t.get v k
  let ds := height 2 d k
  !allow 2 d k || used &&& x.mask != 0 ||
    anchors.contains (row::acc) ||
    (!finish 2 ds && force ds fun d' => force (used ||| x.mask) fun m =>
      force x.last fun z => all5 fun i => force (t.next z i) fun y => go y m d' (row::acc))

def all6 (go : Nat → Bool) := go 6 && go 5 && go 4 && go 3 && go 2 && go 1

def test (t : Table) (rev : Seeds) : Nat → Branch
  | 0 => fun _ _ _ _ => false
  | n+1 => fun v used d acc => all6 (step t rev (test t rev n) v used d acc)

def check (t : Table) (anchors : Seeds) (fuel : Nat) :=
  test t (anchors.map List.reverse) fuel 0 0 0 []

private theorem pick {go : Nat → Bool} (h : all6 go = true)
    (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 6) : go k = true := by
  simp only [all6,Bool.and_eq_true] at h
  have : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  grind

theorem covered (t : Table) (rev : Seeds) (fuel : Nat) (v used d : Nat)
    (acc : List Row) (k : Nat) (rs : List Row)
    (ok : test t rev fuel v used d acc = true)
    (h : valid t ((v,k)::rs)) (rise : drift 2 d ((v,k)::rs))
    (free : ∀ r ∈ (v,k)::rs, used &&& (info t r).mask = 0) :
    ∃ a ∈ rev, a.reverse.IsPrefix (acc.reverse ++ (v,k)::rs) := by
  induction fuel generalizing v used d acc k rs with
  | zero => simp [test] at ok
  | succ n ih =>
    obtain ⟨_,lo,hi,_⟩ := h.1 (v,k) (by simp)
    have yes := pick ok k lo hi
    have e := free (v,k) (by simp)
    change used &&& (t.get v k).mask = 0 at e
    obtain ⟨allow,tail⟩ := rise
    simp [step,allow,e] at yes
    rcases yes with yes | ⟨stop,next⟩
    · exact ⟨(v,k)::acc,yes,rs,by simp⟩
    · cases rs with
      | nil => simp [drift,stop] at tail
      | cons r xs =>
        obtain ⟨i,hi,eq⟩ := h.2.2 [] _ _ _ rfl
        have ok' := all5_ok next i hi
        change t.next (t.get v k).last i = r.1 at eq
        rw [eq] at ok'
        have disj : ∀ a ∈ r::xs, (used ||| (t.get v k).mask) &&& (info t a).mask = 0 := by
          intro a ha
          have sep := (List.pairwise_cons.mp h.2.1).1 a ha
          change (t.get v k).mask &&& (info t a).mask = 0 at sep
          rw [Nat.and_or_distrib_right,free _ (.tail _ ha),sep]
          rfl
        have got := ih _ _ _ _ r.2 xs ok' (tailValid h) tail disj
        simpa [List.append_assoc] using got

theorem sound (t : Table) (anchors : Seeds) (fuel k : Nat) (rs : List Row)
    (ok : check t anchors fuel = true)
    (h : valid t ((0,k)::rs)) (rise : drift 2 0 ((0,k)::rs)) :
    ∃ a ∈ anchors, a.IsPrefix ((0,k)::rs) := by
  obtain ⟨a,ha,hp⟩ := covered t _ fuel 0 0 0 [] k rs ok h rise (by simp)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  exact ⟨s,hs,by simpa using hp⟩

end Fast.Anchor
